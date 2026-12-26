//! Dynamic Linux CCD / L3 topology discovery and scoped CPU thread affinity pinning.
//!
//! Zero external crate dependencies: reads `/sys/devices/system/cpu/` on Linux and uses
//! raw `sched_getaffinity` / `sched_setaffinity` libc symbols with safe fallbacks on
//! non-Linux or single-CCD hosts.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use nodus::PinMode;

/// One L3 cache domain (CCD on AMD Zen chiplet CPUs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreGroup {
    /// Zero-based rank sorted descending by L3 cache size (index 0 = largest / V-Cache CCD).
    pub id: usize,
    /// L3 cache size in bytes (0 if unknown / fallback).
    pub l3_size_bytes: u64,
    /// One primary logical CPU per physical core, sorted ascending.
    pub physical_cpus: Vec<usize>,
    /// SMT sibling logical CPUs on those cores, sorted ascending.
    pub smt_siblings: Vec<usize>,
}

impl CoreGroup {
    /// Returns physical CPUs followed by SMT siblings.
    pub fn all_cpus(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.physical_cpus.len() + self.smt_siblings.len());
        out.extend_from_slice(&self.physical_cpus);
        out.extend_from_slice(&self.smt_siblings);
        out
    }

    /// Total logical CPUs in this L3 domain.
    #[inline]
    pub fn logical_len(&self) -> usize {
        self.physical_cpus.len() + self.smt_siblings.len()
    }
}

/// Detected host CPU / L3 topology sorted largest-L3 CCD first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CpuTopology {
    pub total_logical_cpus: usize,
    pub ccds: Vec<CoreGroup>,
    /// True when at least two L3 domains exist with strictly unequal L3 cache sizes (e.g., X3D).
    pub is_asymmetric_l3: bool,
}

impl CpuTopology {
    /// Detects host CCD/L3 topology from Linux sysfs, with safe fallback elsewhere.
    pub fn detect() -> Self {
        #[cfg(target_os = "linux")]
        {
            if let Some(topo) = detect_linux_sysfs() {
                return topo;
            }
        }
        fallback_topology()
    }

    /// Physical CPUs of CCD0 (largest L3 / 3D V-Cache CCD on asymmetric X3D hosts).
    pub fn ccd0_physical(&self) -> &[usize] {
        self.ccds
            .first()
            .map(|c| c.physical_cpus.as_slice())
            .unwrap_or(&[])
    }

    /// Physical CPUs of CCD1 (standard-L3 / high-clock CCD on dual-CCD X3D hosts).
    /// Falls back to CCD0 physical CPUs on single-CCD systems.
    pub fn ccd1_physical(&self) -> &[usize] {
        self.ccds
            .get(1)
            .or_else(|| self.ccds.first())
            .map(|c| c.physical_cpus.as_slice())
            .unwrap_or(&[])
    }

    /// All physical CPUs across all CCDs (CCD0 first, sorted within each CCD).
    pub fn all_physical(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for ccd in &self.ccds {
            out.extend_from_slice(&ccd.physical_cpus);
        }
        out
    }

    /// All logical CPUs (all physical cores first, then SMT siblings).
    pub fn all_logical(&self) -> Vec<usize> {
        let mut out = self.all_physical();
        for ccd in &self.ccds {
            out.extend_from_slice(&ccd.smt_siblings);
        }
        out
    }

    /// One-line human-readable topology summary.
    pub fn summary(&self) -> String {
        let parts: Vec<String> = self
            .ccds
            .iter()
            .map(|c| {
                let mib = c.l3_size_bytes / (1024 * 1024);
                format!(
                    "CCD{}(L3={}MiB, phys={:?}, smt={:?})",
                    c.id, mib, c.physical_cpus, c.smt_siblings
                )
            })
            .collect();
        format!(
            "logical={} asym_l3={} [{}]",
            self.total_logical_cpus,
            self.is_asymmetric_l3,
            parts.join(", ")
        )
    }
}

/// Scheduling and CCD-placement mode for parallel SAT-LNS / heterogeneous campaigns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SchedMode {
    /// Up to 16x1T work-stealing across all physical cores (+ optional 16T portfolio Stage 2).
    #[default]
    Flat16,
    /// 8x1T work-stealing pinned to CCD0 (3D V-Cache) physical cores (+ 8T `PinMode::Ccd0` Stage 2).
    Ccd0_8t,
    /// 8x1T work-stealing pinned to CCD1 (high-clock) physical cores (+ 8T CCD1 Stage 2).
    Ccd1_8t,
    /// Dual-CCD 16x1T work-stealing (CCD0 + CCD1 physical cores) + 16T `PinMode::Physical` Stage 2.
    Dual16,
    /// Heterogeneous split: CCD0 (V-Cache) runs SAT-LNS continuously while CCD1 (high-clock)
    /// runs SWAR `evolver` feeding deduplicated fresh valid networks into CCD0's live queue.
    SplitCcd,
}

impl SchedMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "flat16" | "flat" => Some(Self::Flat16),
            "ccd0-8t" | "ccd0" | "vcache" => Some(Self::Ccd0_8t),
            "ccd1-8t" | "ccd1" | "freq" => Some(Self::Ccd1_8t),
            "dual16" | "dual" => Some(Self::Dual16),
            "split-ccd" | "split" | "hetero" => Some(Self::SplitCcd),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Flat16 => "flat16",
            Self::Ccd0_8t => "ccd0-8t",
            Self::Ccd1_8t => "ccd1-8t",
            Self::Dual16 => "dual16",
            Self::SplitCcd => "split-ccd",
        }
    }

    /// Physical CPUs assigned to SAT-LNS workers under this mode.
    pub fn sat_cpus(self, topo: &CpuTopology) -> Vec<usize> {
        match self {
            Self::Flat16 | Self::Dual16 => topo.all_physical(),
            Self::Ccd0_8t | Self::SplitCcd => topo.ccd0_physical().to_vec(),
            Self::Ccd1_8t => topo.ccd1_physical().to_vec(),
        }
    }

    /// Physical CPUs assigned to SWAR evolver workers under this mode.
    pub fn evolver_cpus(self, topo: &CpuTopology) -> Vec<usize> {
        match self {
            Self::SplitCcd | Self::Ccd1_8t => topo.ccd1_physical().to_vec(),
            Self::Ccd0_8t => topo.ccd0_physical().to_vec(),
            Self::Flat16 | Self::Dual16 => topo.all_physical(),
        }
    }

    /// `nodus::PinMode` to use when escalating to `PortfolioSolver` under this mode.
    pub fn portfolio_pin(self) -> PinMode {
        match self {
            Self::Ccd0_8t | Self::SplitCcd => PinMode::Ccd0,
            Self::Flat16 | Self::Dual16 => PinMode::Physical,
            Self::Ccd1_8t => PinMode::Off,
        }
    }
}

/// Parses Linux CPU list syntax (e.g., `"0-7,16-23"`) into sorted deduplicated CPU IDs.
pub fn parse_cpu_list(raw: &str) -> Vec<usize> {
    let mut out = Vec::new();
    for part in raw.trim().split(',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((a, b)) = p.split_once('-') {
            if let (Ok(lo), Ok(hi)) = (a.trim().parse::<usize>(), b.trim().parse::<usize>())
                && lo <= hi
                && hi - lo < 4096
            {
                for cpu in lo..=hi {
                    out.push(cpu);
                }
            }
        } else if let Ok(cpu) = p.parse::<usize>() {
            out.push(cpu);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Parses sysfs cache size strings like `"98304K"`, `"32M"`, `"1G"`, or raw byte counts.
pub fn parse_size_bytes(raw: &str) -> Option<u64> {
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }
    let last = s.as_bytes()[s.len() - 1];
    let (num_str, mult) = match last {
        b'K' | b'k' => (&s[..s.len() - 1], 1024u64),
        b'M' | b'm' => (&s[..s.len() - 1], 1024u64 * 1024),
        b'G' | b'g' => (&s[..s.len() - 1], 1024u64 * 1024 * 1024),
        b'B' | b'b' => (&s[..s.len() - 1], 1u64),
        _ => (s, 1u64),
    };
    let val = num_str.trim().parse::<u64>().ok()?;
    val.checked_mul(mult)
}

fn fallback_topology() -> CpuTopology {
    let n = std::thread::available_parallelism()
        .map(|v| v.get())
        .unwrap_or(1)
        .max(1);
    let phys: Vec<usize> = (0..n).collect();
    CpuTopology {
        total_logical_cpus: n,
        ccds: vec![CoreGroup {
            id: 0,
            l3_size_bytes: 0,
            physical_cpus: phys,
            smt_siblings: Vec::new(),
        }],
        is_asymmetric_l3: false,
    }
}

#[cfg(target_os = "linux")]
fn read_trimmed(path: &Path) -> Option<String> {
    fs::read_to_string(path).ok().map(|s| s.trim().to_string())
}

#[cfg(target_os = "linux")]
fn detect_linux_sysfs() -> Option<CpuTopology> {
    let base = Path::new("/sys/devices/system/cpu");
    let online_raw = read_trimmed(&base.join("online"))?;
    let online = parse_cpu_list(&online_raw);
    if online.is_empty() {
        return None;
    }

    // Group logical CPUs by their shared L3 `shared_cpu_list`.
    let mut domains: BTreeMap<Vec<usize>, u64> = BTreeMap::new();
    for &cpu in &online {
        let idx3 = base.join(format!("cpu{cpu}/cache/index3"));
        let shared_raw = read_trimmed(&idx3.join("shared_cpu_list"))?;
        let mut shared = parse_cpu_list(&shared_raw);
        if shared.is_empty() {
            continue;
        }
        shared.retain(|c| online.binary_search(c).is_ok());
        let l3_bytes = read_trimmed(&idx3.join("size"))
            .and_then(|s| parse_size_bytes(&s))
            .unwrap_or(0);
        domains
            .entry(shared)
            .and_modify(|sz| {
                if l3_bytes > *sz {
                    *sz = l3_bytes;
                }
            })
            .or_insert(l3_bytes);
    }

    if domains.is_empty() {
        return None;
    }

    let mut ccds: Vec<CoreGroup> = Vec::with_capacity(domains.len());
    for (shared, l3_size_bytes) in domains {
        // Partition domain logical CPUs into physical primary + SMT siblings.
        let mut cores: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
        for &cpu in &shared {
            let topo_dir = base.join(format!("cpu{cpu}/topology"));
            let pkg = read_trimmed(&topo_dir.join("physical_package_id"))
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(0);
            let core_id = read_trimmed(&topo_dir.join("core_id"))
                .and_then(|s| s.parse::<usize>().ok())
                .or_else(|| {
                    read_trimmed(&topo_dir.join("core_cpus_list"))
                        .and_then(|s| parse_cpu_list(&s).into_iter().next())
                })
                .unwrap_or(cpu);
            cores.entry((pkg, core_id)).or_default().push(cpu);
        }

        let mut physical_cpus = Vec::with_capacity(cores.len());
        let mut smt_siblings = Vec::new();
        for mut sibs in cores.into_values() {
            sibs.sort_unstable();
            if let Some((&first, rest)) = sibs.split_first() {
                physical_cpus.push(first);
                smt_siblings.extend_from_slice(rest);
            }
        }
        physical_cpus.sort_unstable();
        smt_siblings.sort_unstable();

        ccds.push(CoreGroup {
            id: 0,
            l3_size_bytes,
            physical_cpus,
            smt_siblings,
        });
    }

    // Sort largest L3 cache first (3D V-Cache CCD0 first on X3D), then lowest physical CPU ID.
    ccds.sort_by(|a, b| {
        b.l3_size_bytes
            .cmp(&a.l3_size_bytes)
            .then_with(|| a.physical_cpus.first().cmp(&b.physical_cpus.first()))
    });
    for (idx, c) in ccds.iter_mut().enumerate() {
        c.id = idx;
    }

    let is_asymmetric_l3 =
        ccds.len() >= 2 && ccds[0].l3_size_bytes > ccds[1].l3_size_bytes && ccds[1].l3_size_bytes > 0;

    Some(CpuTopology {
        total_logical_cpus: online.len(),
        ccds,
        is_asymmetric_l3,
    })
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn sched_getaffinity(pid: i32, cpusetsize: usize, mask: *mut u64) -> i32;
    fn sched_setaffinity(pid: i32, cpusetsize: usize, mask: *const u64) -> i32;
}

#[cfg(target_os = "linux")]
fn get_raw_mask() -> Option<[u64; 16]> {
    let mut mask = [0u64; 16];
    let rc = unsafe { sched_getaffinity(0, std::mem::size_of_val(&mask), mask.as_mut_ptr()) };
    if rc == 0 { Some(mask) } else { None }
}

#[cfg(target_os = "linux")]
fn set_raw_mask(mask: &[u64; 16]) -> bool {
    let rc = unsafe { sched_setaffinity(0, std::mem::size_of_val(mask), mask.as_ptr()) };
    rc == 0
}

#[cfg(target_os = "linux")]
fn cpus_to_mask(cpus: &[usize]) -> Option<[u64; 16]> {
    let mut mask = [0u64; 16];
    let mut any = false;
    for &cpu in cpus {
        if cpu < 1024 {
            mask[cpu / 64] |= 1u64 << (cpu % 64);
            any = true;
        }
    }
    any.then_some(mask)
}

/// Returns the calling thread's current allowed CPU list (Linux only).
pub fn get_current_affinity() -> Option<Vec<usize>> {
    #[cfg(target_os = "linux")]
    {
        let mask = get_raw_mask()?;
        let mut out = Vec::new();
        for (word_idx, &w) in mask.iter().enumerate() {
            let mut bits = w;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                out.push(word_idx * 64 + b);
                bits &= bits - 1;
            }
        }
        Some(out)
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

/// Pins the calling thread to a single logical CPU (safe no-op returning `false` on non-Linux).
pub fn pin_current_thread_to_cpu(cpu: usize) -> bool {
    pin_current_thread_to_cpus(&[cpu])
}

/// Pins the calling thread to the given CPU set (child threads spawned afterward inherit it on Linux).
pub fn pin_current_thread_to_cpus(cpus: &[usize]) -> bool {
    #[cfg(target_os = "linux")]
    {
        let Some(mask) = cpus_to_mask(cpus) else {
            return false;
        };
        set_raw_mask(&mask)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = cpus;
        false
    }
}

/// RAII guard that restricts the calling thread's CPU affinity to a subset of CPUs
/// (inherited by threads spawned inside the scope on Linux) and restores the previous mask on drop.
pub struct ScopedAffinity {
    #[cfg(target_os = "linux")]
    prev_mask: Option<[u64; 16]>,
    applied: bool,
}

impl ScopedAffinity {
    pub fn new(cpus: &[usize]) -> Self {
        #[cfg(target_os = "linux")]
        {
            let prev_mask = get_raw_mask();
            let applied = if !cpus.is_empty() {
                pin_current_thread_to_cpus(cpus)
            } else {
                false
            };
            Self { prev_mask, applied }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = cpus;
            Self { applied: false }
        }
    }

    #[inline]
    pub fn applied(&self) -> bool {
        self.applied
    }
}

impl Drop for ScopedAffinity {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        {
            if self.applied
                && let Some(ref prev) = self.prev_mask
            {
                let _ = set_raw_mask(prev);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_cpu_list() {
        assert_eq!(
            parse_cpu_list("0-3, 16-18, 2"),
            vec![0, 1, 2, 3, 16, 17, 18]
        );
        assert_eq!(parse_cpu_list("8-15,24-31"), (8..=15).chain(24..=31).collect::<Vec<_>>());
        assert!(parse_cpu_list("").is_empty());
    }

    #[test]
    fn test_parse_size_bytes() {
        assert_eq!(parse_size_bytes("98304K"), Some(98304 * 1024));
        assert_eq!(parse_size_bytes("32M"), Some(32 * 1024 * 1024));
        assert_eq!(parse_size_bytes("1G"), Some(1024 * 1024 * 1024));
        assert_eq!(parse_size_bytes("65536"), Some(65536));
        assert_eq!(parse_size_bytes(""), None);
    }

    #[test]
    fn test_sched_mode_parse_roundtrip() {
        for mode in [
            SchedMode::Flat16,
            SchedMode::Ccd0_8t,
            SchedMode::Ccd1_8t,
            SchedMode::Dual16,
            SchedMode::SplitCcd,
        ] {
            assert_eq!(SchedMode::parse(mode.as_str()), Some(mode));
        }
        assert_eq!(SchedMode::parse("invalid"), None);
    }

    #[test]
    fn test_topology_detect_and_disjoint_ccds() {
        let topo = CpuTopology::detect();
        assert!(topo.total_logical_cpus >= 1);
        assert!(!topo.ccds.is_empty());
        assert!(!topo.ccd0_physical().is_empty());
        if topo.ccds.len() >= 2 {
            assert!(topo.ccds[0].l3_size_bytes >= topo.ccds[1].l3_size_bytes);
            for &c0 in topo.ccd0_physical() {
                assert!(
                    !topo.ccd1_physical().contains(&c0),
                    "CCD0 and CCD1 physical CPUs must be disjoint"
                );
            }
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn test_scoped_affinity_roundtrip() {
        let before = get_current_affinity();
        let Some(ref cpus) = before else {
            return;
        };
        if cpus.is_empty() {
            return;
        }
        {
            let guard = ScopedAffinity::new(&[cpus[0]]);
            if guard.applied() {
                assert_eq!(get_current_affinity(), Some(vec![cpus[0]]));
            }
        }
        assert_eq!(get_current_affinity(), before);
    }
}
