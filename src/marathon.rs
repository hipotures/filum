//! Unattended multi-hour heterogeneous `split-ccd` record-hunting marathon engine.
//!
//! Architecture:
//! - **CCD1 (high-clock physical cores):** Continuously runs alternating SWAR
//!   `sorter_hunter_walk_with_control` and `early_layer_ruin_recreate_with_control` bursts,
//!   deduplicating distinct valid networks by early-layer `O(P)` signature + canonical dual hash
//!   and pushing them into a bounded [`BasinQueue`]. Whenever CCD0 finds a strictly better network
//!   or neutral jump, it is fed back as a fresh elite seed for CCD1.
//! - **CCD0 (largest L3 / 3D V-Cache physical cores):** Continuously runs `N×1T` pinned
//!   incremental CEGAR SAT-LNS workers (`3L`/`4L` Layer-encoded LPT windows; for even `N` under
//!   `auto`, schedules both `self_dual=true` fast sweeps and `self_dual=false` asymmetric sweeps;
//!   for odd `N`, always `self_dual=false`), pulling fresh distinct basins directly from the
//!   bounded queue with zero barrier idle time.
//! - **Coordinator thread:** Performs mandatory **double `2^N` verification** (SWAR + standalone
//!   scalar) on every candidate improvement before updating `best` or writing crash-safe atomic
//!   checkpoints (JSON + human-readable comparator list + scalar proof summary) into `out_dir`,
//!   honors `.a2/pause` and `.a2/stop` (exit code `75`), and flushes live Visualis v1 telemetry
//!   every 2–5 seconds.

use std::collections::{HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use nodus::PinMode;

use crate::cegar_select::CegarSelector;
use crate::evolver::{
    EvolverConfig, NetworkSink, early_layer_ruin_recreate_with_control,
    sorter_hunter_walk_with_control,
};
use crate::lns_sat::{
    LnsConfig, LnsMode, LnsStatus, WindowEncoding, WindowGeometry, estimate_window_difficulty,
    generate_layer_windows, optimize_window_with_selector,
};
use crate::network::Network;
use crate::telemetry::{
    A2_EXIT_STOPPED, A2Control, A2Runtime, ConfigRow, EventRow, MarathonEvolverSample,
    MarathonProgressPoint, MarathonWindowSample, MeasurementStatus, ScoreboardRow,
    VisualisPublisher, now_utc_rfc3339, write_checkpoint_atomic,
};
use crate::topology::{CpuTopology, ScopedAffinity, pin_current_thread_to_cpu};
use crate::verifier::{verify_exhaustive_scalar, verify_exhaustive_swar};

/// Symmetry policy for `split-ccd` SAT-LNS sweeps and CCD1 walks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SelfDualPolicy {
    /// For even `N`, run both `self_dual=true` (fast) and `self_dual=false` (asymmetric) sweeps.
    /// For odd `N`, always force `self_dual=false`.
    #[default]
    Auto,
    /// Prefer `self_dual=true` (still safely disabled for odd `N`).
    On,
    /// Always run asymmetric `self_dual=false` sweeps.
    Off,
}

impl SelfDualPolicy {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Some(Self::Auto),
            "on" | "true" | "1" => Some(Self::On),
            "off" | "false" | "0" => Some(Self::Off),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::On => "on",
            Self::Off => "off",
        }
    }
}

/// One target network tracked in a marathon session.
#[derive(Clone, Debug)]
pub struct MarathonTarget {
    pub id: String,
    pub published_size: usize,
    pub published_depth: usize,
    pub initial_network: Network,
}

/// Configuration for a continuous `split-ccd` marathon run.
#[derive(Clone, Debug)]
pub struct MarathonConfig {
    pub targets: Vec<MarathonTarget>,
    pub secs: u64,
    pub rotate_secs: u64,
    pub out_dir: PathBuf,
    pub win_timeout_ms: u64,
    pub escape_slack: usize,
    pub self_dual: SelfDualPolicy,
    pub max_queue: usize,
    pub telemetry_secs: f64,
    pub checkpoint_secs: u64,
    pub seed: u64,
    pub layer_spans: Vec<usize>,
    pub max_window_k: usize,
    pub evolver_burst_secs: f64,
    pub ccd0_workers: usize,
    pub ccd1_workers: usize,
    pub ccd0_cpus: Vec<usize>,
    pub ccd1_cpus: Vec<usize>,
}

/// Summary returned when a marathon finishes or is interrupted.
#[derive(Clone, Debug)]
pub struct MarathonSummary {
    pub stopped_by_a2: bool,
    pub elapsed_s: f64,
    pub total_windows: u64,
    pub total_unsat: u64,
    pub total_timeouts: u64,
    pub total_improved: u64,
    pub total_neutral: u64,
    pub unique_basins_fed: u64,
    pub total_evolver_moves: u64,
    pub records_found: u64,
}

/// Result of mandatory dual (`SWAR 2^N` + standalone `scalar 2^N`) verification.
#[derive(Clone, Debug)]
pub struct DoubleVerifyReport {
    pub valid: bool,
    pub n: usize,
    pub size: usize,
    pub depth: usize,
    pub total_inputs: u64,
    pub swar_ms: f64,
    pub scalar_ms: f64,
    pub error: Option<String>,
}

/// Verifies a candidate network with BOTH SWAR `2^N` AND standalone scalar `2^N` checks.
///
/// No candidate record may update `best` or be written to disk without passing both checks.
pub fn verify_record_double(net: &Network) -> DoubleVerifyReport {
    if let Err(e) = net.validate_structure() {
        return DoubleVerifyReport {
            valid: false,
            n: net.n,
            size: net.size(),
            depth: net.depth(),
            total_inputs: 1u64.checked_shl(net.n as u32).unwrap_or(0),
            swar_ms: 0.0,
            scalar_ms: 0.0,
            error: Some(format!("structural validation failed: {e}")),
        };
    }

    let t0 = Instant::now();
    let swar = verify_exhaustive_swar(net);
    let swar_ms = t0.elapsed().as_secs_f64() * 1000.0;
    if !swar.valid {
        return DoubleVerifyReport {
            valid: false,
            n: net.n,
            size: net.size(),
            depth: net.depth(),
            total_inputs: swar.total_inputs as u64,
            swar_ms,
            scalar_ms: 0.0,
            error: Some(format!(
                "SWAR 2^N failed: unsorted={}/{} first_ce={:?}",
                swar.unsorted_count, swar.total_inputs, swar.first_counterexample
            )),
        };
    }

    let t1 = Instant::now();
    let pairs = net.as_pairs();
    let scalar = verify_exhaustive_scalar(net.n, &pairs);
    let scalar_ms = t1.elapsed().as_secs_f64() * 1000.0;
    if let Err(ce) = scalar {
        return DoubleVerifyReport {
            valid: false,
            n: net.n,
            size: net.size(),
            depth: net.depth(),
            total_inputs: swar.total_inputs as u64,
            swar_ms,
            scalar_ms,
            error: Some(format!("scalar 2^N failed: counterexample={ce}")),
        };
    }

    DoubleVerifyReport {
        valid: true,
        n: net.n,
        size: net.size(),
        depth: net.depth(),
        total_inputs: swar.total_inputs as u64,
        swar_ms,
        scalar_ms,
        error: None,
    }
}

/// Computes a dual-invariant canonical fingerprint of the first 2 ASAP layers (`L00..L01`)
/// without running a `2^N` sweep.
pub fn early_prefix_signature(net: &Network) -> u64 {
    let canon = net.canonical_form_with_dual();
    let layers = canon.layers();
    let mut h = 0xCBF2_9CE4_8422_2325u64 ^ (canon.n as u64);
    for layer in layers.iter().take(2) {
        h ^= (layer.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h = h.wrapping_mul(0x0100_0000_01B3);
        for &c in layer {
            let code = ((c.i as u64) << 8) | (c.j as u64);
            h ^= code;
            h = h.wrapping_mul(0x0100_0000_01B3);
        }
    }
    h ^= h >> 30;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^ (h >> 31)
}

/// Computes a fast, 100% dual-invariant structural deduplication key based on ASAP-canonical
/// layers (`canonical_form_with_dual`) and its first 2 ASAP layers (`L00..L01`) — with zero
/// `2^N` SWAR sweep overhead and full dual invariance on asymmetric/odd-`N` networks.
pub fn basin_signature(net: &Network) -> u64 {
    let canon = net.canonical_form_with_dual();
    let layers = canon.layers();
    let mut l01_h = 0xCBF2_9CE4_8422_2325u64 ^ (canon.n as u64);
    for layer in layers.iter().take(2) {
        l01_h ^= (layer.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        l01_h = l01_h.wrapping_mul(0x0100_0000_01B3);
        for &c in layer {
            let code = ((c.i as u64) << 8) | (c.j as u64);
            l01_h ^= code;
            l01_h = l01_h.wrapping_mul(0x0100_0000_01B3);
        }
    }
    let canon_fp = canon.canonical_fingerprint();
    let mut h = canon_fp ^ l01_h.rotate_left(19);
    h ^= (canon.size() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= (canon.depth() as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 30;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^ (h >> 31)
}

/// Bounded deduplicated FIFO/freshest-eviction queue connecting CCD1 -> CCD0.
pub struct BasinQueue {
    cap: usize,
    inner: Mutex<BasinQueueInner>,
    unique_fed: AtomicU64,
    consumed: AtomicU64,
}

struct BasinQueueInner {
    queue: VecDeque<Network>,
    seen: HashSet<u64>,
    early_prefixes: HashSet<u64>,
    max_seen: usize,
}

impl BasinQueue {
    pub fn new(cap: usize) -> Self {
        Self {
            cap: cap.max(1),
            inner: Mutex::new(BasinQueueInner {
                queue: VecDeque::with_capacity(cap.max(1)),
                seen: HashSet::new(),
                early_prefixes: HashSet::new(),
                max_seen: 250_000,
            }),
            unique_fed: AtomicU64::new(0),
            consumed: AtomicU64::new(0),
        }
    }

    #[inline]
    pub fn cap(&self) -> usize {
        self.cap
    }

    /// Resets queued basins and dedup table (used when rotating targets or landing a new record).
    pub fn reset_with_seed(&self, seed: &Network) {
        let sig = basin_signature(seed);
        let pfx = early_prefix_signature(seed);
        let mut g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        g.queue.clear();
        g.seen.clear();
        g.early_prefixes.clear();
        g.seen.insert(sig);
        g.early_prefixes.insert(pfx);
        g.queue.push_back(seed.clone());
        self.unique_fed.fetch_add(1, Ordering::Relaxed);
    }

    /// Attempts to insert a genuinely distinct network (computes `basin_signature` lock-free).
    ///
    /// When the bounded queue is full, drops the oldest entry so CCD0 always pulls the freshest
    /// basins without unbounded memory growth during multi-hour runs.
    pub fn push_distinct(&self, net: Network) -> bool {
        let sig = basin_signature(&net);
        let pfx = early_prefix_signature(&net);
        let mut g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        if g.seen.len() >= g.max_seen {
            // Keep memory strictly bounded on multi-hour runs while preserving active items.
            let active: Vec<u64> = g.queue.iter().map(basin_signature).collect();
            g.seen.clear();
            for s in active {
                g.seen.insert(s);
            }
        }
        if !g.seen.insert(sig) {
            return false;
        }
        if g.early_prefixes.len() < 100_000 {
            g.early_prefixes.insert(pfx);
        }
        if g.queue.len() >= self.cap {
            g.queue.pop_front();
        }
        g.queue.push_back(net);
        self.unique_fed.fetch_add(1, Ordering::Relaxed);
        true
    }

    /// Pops the freshest distinct basin (`LIFO` so CCD0 immediately attacks newly discovered diversity).
    pub fn pop_freshest(&self) -> Option<Network> {
        let mut g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let item = g.queue.pop_back();
        if item.is_some() {
            self.consumed.fetch_add(1, Ordering::Relaxed);
        }
        item
    }

    pub fn len(&self) -> usize {
        self.inner.lock().unwrap_or_else(|e| e.into_inner()).queue.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn unique_fed(&self) -> u64 {
        self.unique_fed.load(Ordering::Relaxed)
    }

    pub fn basins_consumed(&self) -> u64 {
        self.consumed.load(Ordering::Relaxed)
    }

    pub fn distinct_early_prefixes(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .early_prefixes
            .len()
    }
}

/// Checks if `a` strictly improves over `b` (`size` first, then `depth`).
#[inline]
pub fn is_strict_improvement(a: &Network, b: &Network) -> bool {
    a.size() < b.size() || (a.size() == b.size() && a.depth() < b.depth())
}

/// Formats a human-readable comparator list + standalone scalar `2^N` proof summary.
pub fn format_proof_summary(
    target_id: &str,
    published_size: usize,
    published_depth: usize,
    net: &Network,
    report: &DoubleVerifyReport,
    elapsed_s: f64,
    kind_label: &str,
) -> String {
    let mut out = String::new();
    out.push_str(&format!("# sortnet {kind_label} — {target_id}\n"));
    out.push_str(&format!("timestamp_utc: {}\n", now_utc_rfc3339()));
    out.push_str(&format!("target: {target_id}\n"));
    out.push_str(&format!("n: {}\n", net.n));
    out.push_str(&format!("size: {} (published {published_size}, delta {:+})\n", net.size(), net.size() as isize - published_size as isize));
    out.push_str(&format!("depth: {} (published {published_depth}, delta {:+})\n", net.depth(), net.depth() as isize - published_depth as isize));
    out.push_str(&format!("self_dual: {}\n", net.is_self_dual()));
    out.push_str(&format!("elapsed_s: {elapsed_s:.2}\n"));
    out.push_str(&format!(
        "double_verify: {} (total_inputs={} swar_ms={:.3} scalar_ms={:.3})\n",
        if report.valid { "PASS" } else { "FAIL" },
        report.total_inputs,
        report.swar_ms,
        report.scalar_ms
    ));
    if let Some(ref err) = report.error {
        out.push_str(&format!("verify_error: {err}\n"));
    }
    out.push_str("\n# Comparator list (ASAP layers)\n");
    out.push_str(&net.to_text());
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// Atomically writes verified network JSON, human-readable comparator list, and proof summary
/// into `out_dir`. Refuses to write unverified networks.
pub fn write_marathon_checkpoint(
    out_dir: &Path,
    target: &MarathonTarget,
    best: &Network,
    report: &DoubleVerifyReport,
    elapsed_s: f64,
    is_record: bool,
) -> Result<(PathBuf, PathBuf, PathBuf), String> {
    if !report.valid {
        return Err(format!(
            "refusing to write unverified network for {}: {:?}",
            target.id, report.error
        ));
    }
    std::fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    let prefix = if is_record {
        format!(
            "RECORD_{}_N{}L{}D{}",
            target.id, best.n, best.size(), best.depth()
        )
    } else {
        format!("checkpoint_{}", target.id)
    };
    let json_path = out_dir.join(format!("{prefix}.json"));
    let txt_path = out_dir.join(format!("{prefix}.txt"));
    let proof_path = out_dir.join(format!("{prefix}.proof.txt"));

    let mut tagged = best.clone();
    tagged.name = Some(format!(
        "{}_N{}L{}D{}",
        target.id, best.n, best.size(), best.depth()
    ));
    tagged.source = Some(if is_record {
        "sortnet split-ccd marathon (SWAR+scalar 2^N verified record)".to_string()
    } else {
        "sortnet split-ccd marathon (SWAR+scalar 2^N verified checkpoint)".to_string()
    });

    let label = if is_record { "RECORD" } else { "CHECKPOINT" };
    let proof_txt = format_proof_summary(
        &target.id,
        target.published_size,
        target.published_depth,
        &tagged,
        report,
        elapsed_s,
        label,
    );

    write_checkpoint_atomic(&json_path, &tagged.to_json())?;
    write_checkpoint_atomic(&txt_path, &tagged.to_text())?;
    write_checkpoint_atomic(&proof_path, &proof_txt)?;

    // Also keep a stable latest checkpoint pointer per target when landing a record.
    if is_record {
        let latest_json = out_dir.join(format!("best_{}.json", target.id));
        let latest_proof = out_dir.join(format!("best_{}.proof.txt", target.id));
        write_checkpoint_atomic(&latest_json, &tagged.to_json())?;
        write_checkpoint_atomic(&latest_proof, &proof_txt)?;
    }

    Ok((json_path, txt_path, proof_path))
}

/// Estimates comparator count `k` inside a `WindowGeometry`.
fn estimate_window_k(layers: &[Vec<crate::network::Comparator>], geom: &WindowGeometry) -> usize {
    match geom {
        WindowGeometry::LayerSlice {
            start_layer,
            num_layers,
        } => {
            let start = (*start_layer).min(layers.len());
            let end = start.saturating_add(*num_layers).min(layers.len());
            layers[start..end].iter().map(Vec::len).sum()
        }
        WindowGeometry::ComparatorSlice { len, .. } => *len,
        WindowGeometry::WireSubset {
            start_layer,
            end_layer,
            ..
        } => {
            let start = (*start_layer).min(layers.len());
            let end = (*end_layer).min(layers.len());
            if start >= end {
                0
            } else {
                layers[start..end].iter().map(Vec::len).sum()
            }
        }
    }
}

/// Builds prioritized LPT SAT-LNS window items for one basin network.
///
/// - For even `N` with [`SelfDualPolicy::Auto`], schedules BOTH `self_dual=true` (fast)
///   and `self_dual=false` (asymmetric) sweeps so non-symmetric records are never missed.
/// - For odd `N`, always forces `self_dual=false`.
/// - When `max_window_k > 0`, skips asymmetric windows with `k > max_window_k` (and self-dual
///   windows with `k > max_window_k + 8`, since self-dual symmetry halves orbit variables) so
///   SAT workers do not burn wall time on chronically timing-out windows.
pub fn build_marathon_windows(
    net: &Network,
    layer_spans: &[usize],
    policy: SelfDualPolicy,
    base_seed: u64,
    max_window_k: usize,
) -> Vec<ScheduledWindow> {
    let is_even = (net.n & 1) == 0;
    let is_sd_net = net.is_self_dual();
    let sd_modes: Vec<bool> = match (is_even, policy) {
        (false, _) => vec![false],
        (true, SelfDualPolicy::Off) => vec![false],
        (true, SelfDualPolicy::On) => {
            if is_sd_net {
                vec![true]
            } else {
                vec![false]
            }
        }
        (true, SelfDualPolicy::Auto) => {
            if is_sd_net {
                vec![true, false]
            } else {
                vec![false]
            }
        }
    };

    let layers = net.layers();
    let mut out = Vec::new();
    let mut seq = 0u64;
    let k_limit = if max_window_k == 0 {
        usize::MAX
    } else {
        max_window_k
    };
    for &sd in &sd_modes {
        for &span in layer_spans {
            if span == 0 || span > net.depth() {
                continue;
            }
            for geom in generate_layer_windows(net, span) {
                let k = estimate_window_k(&layers, &geom);
                if k > k_limit {
                    continue;
                }
                let mut priority = estimate_window_difficulty(net, &geom, 0);
                // Prioritize fast self-dual sweeps slightly ahead of full asymmetric sweeps.
                if sd {
                    priority = priority.saturating_add(1 << 20);
                }
                // Favor 3L slightly ahead of 4L for quicker UNSAT/hit feedback.
                if span == 3 {
                    priority = priority.saturating_add(1 << 16);
                }
                out.push(ScheduledWindow {
                    geom,
                    extra_layers: 0,
                    self_dual: sd,
                    seed: base_seed.wrapping_add(seq.wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    priority,
                });
                seq += 1;
            }
        }
    }

    // Highest priority first (LPT + self-dual fast sweep first).
    out.sort_by(|a, b| b.priority.cmp(&a.priority));
    out
}

/// One queued SAT-LNS window task for CCD0 workers.
#[derive(Clone, Debug)]
pub struct ScheduledWindow {
    pub geom: WindowGeometry,
    pub extra_layers: usize,
    pub self_dual: bool,
    pub seed: u64,
    pub priority: u64,
}

struct WindowWorkItem {
    epoch: u64,
    target_idx: usize,
    basin: Arc<Network>,
    window: ScheduledWindow,
}

struct WindowCompletion {
    epoch: u64,
    target_idx: usize,
    window_k: usize,
    solve_ms: f64,
    clauses: usize,
    cegar_rounds: usize,
    status: LnsStatus,
    self_dual: bool,
    candidate: Option<Network>,
}

struct EvolverBurstReport {
    epoch: u64,
    target_idx: usize,
    mode: &'static str,
    steps: u64,
    elapsed_secs: f64,
    pool_size: usize,
    basins_pushed: u64,
    candidate: Option<Network>,
}

struct TargetState {
    target: MarathonTarget,
    best: Network,
    windows: u64,
    unsat: u64,
    timeouts: u64,
    improved: u64,
    neutral: u64,
    evolver_moves: u64,
    last_verify_ok: bool,
}

struct SharedTargetControl {
    epoch: AtomicU64,
    active_target_idx: AtomicU64,
    elite_seed: Mutex<Network>,
    escape_seeds: Mutex<VecDeque<Network>>,
    queue: Arc<BasinQueue>,
    work_queue: Mutex<VecDeque<WindowWorkItem>>,
    /// Single-flight refill guard: prevents concurrent CCD0 workers from popping and
    /// discarding distinct basins when `work_queue` runs dry.
    refill_lock: Mutex<()>,
    stop_flag: Arc<AtomicBool>,
    pause_flag: AtomicBool,
    best_size: AtomicU64,
    best_depth: AtomicU64,
    max_depth: AtomicU64, // u64::MAX means no cap
}

impl SharedTargetControl {
    fn switch_target(
        &self,
        new_idx: usize,
        seed: &Network,
        max_depth: Option<usize>,
        layer_spans: &[usize],
        policy: SelfDualPolicy,
        base_seed: u64,
        max_window_k: usize,
    ) {
        let ep = self.epoch.fetch_add(1, Ordering::AcqRel) + 1;
        self.active_target_idx
            .store(new_idx as u64, Ordering::Release);
        self.best_size.store(seed.size() as u64, Ordering::Release);
        self.best_depth
            .store(seed.depth() as u64, Ordering::Release);
        self.max_depth
            .store(max_depth.map_or(u64::MAX, |d| d as u64), Ordering::Release);
        *self.elite_seed.lock().unwrap_or_else(|e| e.into_inner()) = seed.clone();
        self.escape_seeds
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clear();
        self.queue.reset_with_seed(seed);

        let arc_net = Arc::new(seed.clone());
        let wins = build_marathon_windows(seed, layer_spans, policy, base_seed ^ ep, max_window_k);
        let mut wq = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
        wq.clear();
        for w in wins {
            wq.push_back(WindowWorkItem {
                epoch: ep,
                target_idx: new_idx,
                basin: Arc::clone(&arc_net),
                window: w,
            });
        }
    }

    fn update_elite(
        &self,
        new_best: &Network,
        layer_spans: &[usize],
        policy: SelfDualPolicy,
        seed_mix: u64,
        max_window_k: usize,
    ) {
        let ep = self.epoch.fetch_add(1, Ordering::AcqRel) + 1;
        let idx = self.active_target_idx.load(Ordering::Acquire) as usize;
        self.best_size
            .store(new_best.size() as u64, Ordering::Release);
        self.best_depth
            .store(new_best.depth() as u64, Ordering::Release);
        *self.elite_seed.lock().unwrap_or_else(|e| e.into_inner()) = new_best.clone();
        self.queue.reset_with_seed(new_best);

        let arc_net = Arc::new(new_best.clone());
        let wins = build_marathon_windows(new_best, layer_spans, policy, seed_mix ^ ep, max_window_k);
        let mut wq = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
        wq.clear();
        for w in wins {
            wq.push_back(WindowWorkItem {
                epoch: ep,
                target_idx: idx,
                basin: Arc::clone(&arc_net),
                window: w,
            });
        }
    }

    fn feed_neutral_seed(&self, net: &Network) {
        let mut esc = self.escape_seeds.lock().unwrap_or_else(|e| e.into_inner());
        if esc.len() >= 16 {
            esc.pop_front();
        }
        esc.push_back(net.clone());
        drop(esc);
        self.queue.push_distinct(net.clone());
    }

    fn next_window(
        &self,
        layer_spans: &[usize],
        policy: SelfDualPolicy,
        seed_counter: &AtomicU64,
        max_window_k: usize,
    ) -> Option<WindowWorkItem> {
        // Fast path: pop next window from active queue without contending on refill_lock.
        {
            let mut wq = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(item) = wq.pop_front() {
                return Some(item);
            }
        }

        // Single-flight refill path: only one worker pops from BasinQueue and populates
        // work_queue, ensuring zero silently dropped basins and exact `basins_consumed`.
        let _refill_guard = self.refill_lock.lock().unwrap_or_else(|e| e.into_inner());
        {
            let mut wq = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(item) = wq.pop_front() {
                return Some(item);
            }
        }

        let ep = self.epoch.load(Ordering::Acquire);
        let target_idx = self.active_target_idx.load(Ordering::Acquire) as usize;
        let basin_net = self
            .queue
            .pop_freshest()
            .unwrap_or_else(|| self.elite_seed.lock().unwrap_or_else(|e| e.into_inner()).clone());
        let mix = seed_counter.fetch_add(0x9E37_79B9_7F4A_7C15, Ordering::Relaxed);
        let wins = build_marathon_windows(&basin_net, layer_spans, policy, mix, max_window_k);
        if wins.is_empty() {
            return None;
        }
        let arc_net = Arc::new(basin_net);
        let mut wq = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
        if self.epoch.load(Ordering::Acquire) != ep {
            // Epoch changed while computing windows; return fresh item if switch/update already refilled.
            return wq.pop_front();
        }
        for w in wins {
            wq.push_back(WindowWorkItem {
                epoch: ep,
                target_idx,
                basin: Arc::clone(&arc_net),
                window: w,
            });
        }
        wq.pop_front()
    }
}

fn build_scoreboard(states: &[TargetState]) -> Vec<ScoreboardRow> {
    states
        .iter()
        .map(|s| ScoreboardRow {
            target: s.target.id.clone(),
            published_size: s.target.published_size as i64,
            published_depth: s.target.published_depth as i64,
            best_size: s.best.size() as i64,
            best_depth: s.best.depth() as i64,
            delta_size: s.best.size() as i64 - s.target.published_size as i64,
            delta_depth: s.best.depth() as i64 - s.target.published_depth as i64,
            verify_status: if s.last_verify_ok {
                "PASS".to_string()
            } else {
                "FAIL".to_string()
            },
            windows_attempted: s.windows as i64,
            unsat_count: s.unsat as i64,
            sat_improved: s.improved as i64,
            neutral_jumps: s.neutral as i64,
            timeouts: s.timeouts as i64,
            evolver_moves: s.evolver_moves as i64,
        })
        .collect()
}

fn try_flush_telemetry(pub_v: &mut VisualisPublisher, force: bool, status: Option<MeasurementStatus>) {
    if let Err(e) = pub_v.flush_buffered_if_due(force, status) {
        eprintln!("visualis flush warning: {e}");
    }
}

/// Reads Linux cgroup v2 `cpu.max` integer core ceiling (rounded down, minimum 1).
#[cfg(target_os = "linux")]
pub fn detect_cgroup_cpu_quota() -> Option<usize> {
    let cgroup_file = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let rel_path = cgroup_file
        .lines()
        .find_map(|line| line.strip_prefix("0::"))?
        .trim();
    let full = if rel_path.is_empty() || rel_path == "/" {
        PathBuf::from("/sys/fs/cgroup/cpu.max")
    } else {
        PathBuf::from("/sys/fs/cgroup")
            .join(rel_path.trim_start_matches('/'))
            .join("cpu.max")
    };
    let raw = std::fs::read_to_string(full).ok()?;
    let mut parts = raw.split_whitespace();
    let quota_str = parts.next()?;
    if quota_str == "max" {
        return None;
    }
    let quota = quota_str.parse::<u64>().ok()?;
    let period = parts.next()?.parse::<u64>().ok()?;
    if period == 0 {
        return None;
    }
    Some(((quota / period) as usize).max(1))
}

#[cfg(not(target_os = "linux"))]
pub fn detect_cgroup_cpu_quota() -> Option<usize> {
    None
}

/// Resolves disjoint CCD0 and CCD1 CPU sets without oversubscribing inside sandboxes
/// where `/sys/devices/system/cpu/` is hidden (`bwrap` `cpu-strict`).
pub fn resolve_split_ccd_cpus(
    topo: &CpuTopology,
    explicit_ccd0: &[usize],
    explicit_ccd1: &[usize],
    ccd0_workers: usize,
    ccd1_workers: usize,
    cgroup_quota: Option<usize>,
) -> (Vec<usize>, Vec<usize>, &'static str) {
    let (mut c0, mut c1, source) = if !explicit_ccd0.is_empty() || !explicit_ccd1.is_empty() {
        let a = if !explicit_ccd0.is_empty() {
            explicit_ccd0.to_vec()
        } else {
            topo.ccd0_physical().to_vec()
        };
        let b = if !explicit_ccd1.is_empty() {
            explicit_ccd1.to_vec()
        } else {
            topo.ccd1_physical().to_vec()
        };
        (a, b, "explicit")
    } else if topo.ccds.len() >= 2 {
        (
            topo.ccd0_physical().to_vec(),
            topo.ccd1_physical().to_vec(),
            "sysfs",
        )
    } else {
        // Fallback when sysfs L3 topology is unavailable (e.g. inside bwrap):
        // Never duplicate the full logical CPU list across both CCDs.
        let all = topo.ccd0_physical();
        let budget = match cgroup_quota {
            Some(q) => q.min(all.len()).max(2),
            None => (all.len() / 2).max(2).min(all.len()),
        };
        let half = (budget / 2).max(1);
        let a = all[..half.min(all.len())].to_vec();
        let b_start = half.min(all.len());
        let b_end = (half * 2).min(all.len());
        let b = if b_start < b_end {
            all[b_start..b_end].to_vec()
        } else {
            a.clone()
        };
        (a, b, "fallback-bounded")
    };

    if ccd0_workers > 0 {
        c0.truncate(ccd0_workers.max(1));
    }
    if ccd1_workers > 0 {
        c1.truncate(ccd1_workers.max(1));
    }
    if c0.is_empty() {
        c0.push(0);
    }
    if c1.is_empty() {
        c1.push(c0[0]);
    }
    (c0, c1, source)
}

/// Runs the continuous unattended `split-ccd` marathon until `cfg.secs` expires or `.a2/stop`
/// is signaled (exits with [`A2_EXIT_STOPPED`] = `75` if stopped by A2).
pub fn run_split_ccd_marathon(
    cfg: &MarathonConfig,
    a2: &A2Runtime,
    telemetry: &mut VisualisPublisher,
) -> MarathonSummary {
    assert!(!cfg.targets.is_empty(), "marathon requires at least one target");
    let topo = CpuTopology::detect();
    let quota = detect_cgroup_cpu_quota();
    let (ccd0_cpus, ccd1_cpus, ccd_source) = resolve_split_ccd_cpus(
        &topo,
        &cfg.ccd0_cpus,
        &cfg.ccd1_cpus,
        cfg.ccd0_workers,
        cfg.ccd1_workers,
        quota,
    );
    let n_ccd0 = ccd0_cpus.len().max(1);
    let n_ccd1 = ccd1_cpus.len().max(1);
    let layer_spans = if cfg.layer_spans.is_empty() {
        vec![3]
    } else {
        cfg.layer_spans.clone()
    };
    let max_window_k = cfg.max_window_k;

    let t_start = Instant::now();
    let deadline = t_start + Duration::from_secs(cfg.secs.max(1));
    let rotate_interval = Duration::from_secs(cfg.rotate_secs.max(60));
    let ckpt_interval = Duration::from_secs(cfg.checkpoint_secs.max(30));

    let mut states: Vec<TargetState> = cfg
        .targets
        .iter()
        .map(|t| {
            let report = verify_record_double(&t.initial_network);
            if !report.valid {
                eprintln!(
                    "fatal: initial target {} failed double 2^N verification: {:?}",
                    t.id, report.error
                );
                std::process::exit(1);
            }
            TargetState {
                target: t.clone(),
                best: t.initial_network.clone(),
                windows: 0,
                unsat: 0,
                timeouts: 0,
                improved: 0,
                neutral: 0,
                evolver_moves: 0,
                last_verify_ok: true,
            }
        })
        .collect();

    let mut active_idx = 0usize;
    let initial_best = states[active_idx].best.clone();
    let shared = Arc::new(SharedTargetControl {
        epoch: AtomicU64::new(0),
        active_target_idx: AtomicU64::new(0),
        elite_seed: Mutex::new(initial_best.clone()),
        escape_seeds: Mutex::new(VecDeque::new()),
        queue: Arc::new(BasinQueue::new(cfg.max_queue)),
        work_queue: Mutex::new(VecDeque::new()),
        refill_lock: Mutex::new(()),
        stop_flag: Arc::new(AtomicBool::new(false)),
        pause_flag: AtomicBool::new(false),
        best_size: AtomicU64::new(initial_best.size() as u64),
        best_depth: AtomicU64::new(initial_best.depth() as u64),
        max_depth: AtomicU64::new(states[active_idx].target.published_depth as u64),
    });
    shared.switch_target(
        active_idx,
        &initial_best,
        Some(states[active_idx].target.published_depth),
        &layer_spans,
        cfg.self_dual,
        cfg.seed,
        max_window_k,
    );

    println!(
        "marathon(split-ccd) START: targets=[{}] secs={} ccd_src={} ccd0={:?} ccd1={:?} total_workers={} quota={:?} win_timeout_ms={} layer_spans={:?} max_window_k={} escape_slack={} self_dual={} out_dir={} telemetry_secs={:.1}",
        cfg.targets
            .iter()
            .map(|t| t.id.as_str())
            .collect::<Vec<_>>()
            .join(","),
        cfg.secs,
        ccd_source,
        ccd0_cpus,
        ccd1_cpus,
        n_ccd0 + n_ccd1,
        quota,
        cfg.win_timeout_ms,
        layer_spans,
        max_window_k,
        cfg.escape_slack,
        cfg.self_dual.as_str(),
        cfg.out_dir.display(),
        cfg.telemetry_secs
    );
    if let Some(exp_dir) = telemetry.experiment_dir() {
        println!(
            "visualis: experiment_id={} spool_dir={}",
            telemetry.experiment_id(),
            exp_dir.display()
        );
    }

    telemetry.set_config(vec![
        ConfigRow {
            key: "mode".to_string(),
            value: "split-ccd marathon".to_string(),
        },
        ConfigRow {
            key: "targets".to_string(),
            value: cfg
                .targets
                .iter()
                .map(|t| t.id.as_str())
                .collect::<Vec<_>>()
                .join(","),
        },
        ConfigRow {
            key: "secs".to_string(),
            value: cfg.secs.to_string(),
        },
        ConfigRow {
            key: "ccd0_cpus".to_string(),
            value: format!("{ccd0_cpus:?}"),
        },
        ConfigRow {
            key: "ccd1_cpus".to_string(),
            value: format!("{ccd1_cpus:?}"),
        },
        ConfigRow {
            key: "ccd_source".to_string(),
            value: ccd_source.to_string(),
        },
        ConfigRow {
            key: "win_timeout_ms".to_string(),
            value: cfg.win_timeout_ms.to_string(),
        },
        ConfigRow {
            key: "escape_slack".to_string(),
            value: cfg.escape_slack.to_string(),
        },
        ConfigRow {
            key: "self_dual".to_string(),
            value: cfg.self_dual.as_str().to_string(),
        },
        ConfigRow {
            key: "layer_spans".to_string(),
            value: format!("{layer_spans:?}"),
        },
        ConfigRow {
            key: "max_window_k".to_string(),
            value: if max_window_k == 0 {
                "unlimited".to_string()
            } else {
                max_window_k.to_string()
            },
        },
        ConfigRow {
            key: "max_queue".to_string(),
            value: cfg.max_queue.to_string(),
        },
        ConfigRow {
            key: "out_dir".to_string(),
            value: cfg.out_dir.display().to_string(),
        },
    ]);
    telemetry.set_scoreboard(build_scoreboard(&states));
    let t0_utc = now_utc_rfc3339();
    telemetry.record_marathon_progress(MarathonProgressPoint {
        time: t0_utc.clone(),
        elapsed_s: 0.0,
        best_size: Some(states[active_idx].best.size() as i64),
        best_depth: Some(states[active_idx].best.depth() as i64),
        delta_size: Some(
            states[active_idx].best.size() as i64 - states[active_idx].target.published_size as i64,
        ),
        unique_basins_fed: shared.queue.unique_fed() as i64,
        basins_consumed: shared.queue.basins_consumed() as i64,
        ccd1_msteps_per_sec: 0.0,
        ccd0_unsat_per_min: 0.0,
        windows_attempted: 0,
        unsat_count: 0,
        sat_improved: 0,
        neutral_jumps: 0,
        timeouts: 0,
        queue_depth: shared.queue.len() as i64,
    });
    telemetry.record_event(EventRow {
        time: t0_utc,
        event: "START".to_string(),
        detail: format!(
            "split-ccd marathon started: active={} ccd0={:?} ccd1={:?}",
            states[active_idx].target.id, ccd0_cpus, ccd1_cpus
        ),
    });
    try_flush_telemetry(telemetry, true, Some(MeasurementStatus::Running));

    // Channels feeding real-time completions from CCD0 workers and CCD1 bursts to coordinator.
    let (win_tx, win_rx) = mpsc::channel::<WindowCompletion>();
    let (ev_tx, ev_rx) = mpsc::channel::<EvolverBurstReport>();

    // Spawn CCD1 continuous alternating evolver thread (pinned to high-clock CCD1 physical cores).
    let ev_shared = Arc::clone(&shared);
    let ev_cpus = ccd1_cpus.clone();
    let ev_burst_secs = cfg.evolver_burst_secs.clamp(1.0, 15.0);
    let ev_escape_slack = cfg.escape_slack;
    let ev_self_dual = cfg.self_dual;
    let ev_base_seed = cfg.seed;
    let ev_handle = thread::spawn(move || {
        let _aff = ScopedAffinity::new(&ev_cpus);
        let mut burst_idx = 0u64;
        let mut hunter_burst_idx = 0u64;
        let mut ruin_burst_idx = 0u64;
        let mut last_epoch = u64::MAX;
        let mut recent_cand: Arc<Mutex<Option<Network>>> = Arc::new(Mutex::new(None));

        while !ev_shared.stop_flag.load(Ordering::Relaxed) && Instant::now() < deadline {
            if ev_shared.pause_flag.load(Ordering::Relaxed) {
                thread::sleep(Duration::from_millis(250));
                continue;
            }
            let remaining = deadline.saturating_duration_since(Instant::now()).as_secs_f64();
            if remaining < 0.2 {
                break;
            }
            let burst_secs = ev_burst_secs.min(remaining);
            let cur_epoch = ev_shared.epoch.load(Ordering::Acquire);
            if cur_epoch != last_epoch {
                last_epoch = cur_epoch;
                recent_cand = Arc::new(Mutex::new(None));
            }
            let target_idx = ev_shared.active_target_idx.load(Ordering::Acquire) as usize;
            let best_sz = ev_shared.best_size.load(Ordering::Acquire) as usize;
            let best_dp = ev_shared.best_depth.load(Ordering::Acquire) as usize;
            let md_raw = ev_shared.max_depth.load(Ordering::Acquire);
            let max_depth = (md_raw != u64::MAX).then_some(md_raw as usize);
            let elite = ev_shared.elite_seed.lock().unwrap_or_else(|e| e.into_inner()).clone();

            // Decide burst mode BEFORE popping escape_seeds so ruin pops 1 seed instead of discarding 2.
            let queue_high = ev_shared.queue.len() * 4 >= ev_shared.queue.cap() * 3;
            let use_ruin = if queue_high {
                (burst_idx % 4) != 0
            } else {
                (burst_idx & 1) == 1
            };
            let eff_slack = if queue_high {
                ev_escape_slack.saturating_add(1)
            } else {
                ev_escape_slack
            };
            let pop_limit = if use_ruin { 1 } else { 3 };
            let mut seeds = vec![elite.clone()];
            {
                let mut esc = ev_shared.escape_seeds.lock().unwrap_or_else(|e| e.into_inner());
                for _ in 0..pop_limit {
                    if let Some(s) = esc.pop_front() {
                        if s.n == elite.n {
                            seeds.push(s);
                        }
                    }
                }
            }

            let pushed_this_burst = Arc::new(AtomicU64::new(0));
            let pushed_sink = Arc::clone(&pushed_this_burst);
            let queue_sink = Arc::clone(&ev_shared.queue);
            let cand_sink = Arc::clone(&recent_cand);
            let esc_sink = Arc::clone(&ev_shared);
            let epoch_at_start = cur_epoch;
            let sink: NetworkSink = Arc::new(move |cand: Network| {
                if esc_sink.epoch.load(Ordering::Acquire) != epoch_at_start {
                    return;
                }
                let cs = cand.size();
                let cd = cand.depth();
                let depth_ok = max_depth.is_none_or(|md| cd <= md);
                if depth_ok && (cs < best_sz || (cs == best_sz && cd < best_dp)) {
                    let mut slot = cand_sink.lock().unwrap_or_else(|e| e.into_inner());
                    let replace = match slot.as_ref() {
                        None => true,
                        Some(prev) => is_strict_improvement(&cand, prev),
                    };
                    if replace {
                        *slot = Some(cand.clone());
                    }
                }
                if depth_ok && cs <= best_sz && queue_sink.push_distinct(cand) {
                    pushed_sink.fetch_add(1, Ordering::Relaxed);
                }
            });

            let ruin_seed = if seeds.len() > 1 {
                &seeds[1]
            } else {
                &elite
            };
            let is_even = (elite.n & 1) == 0;
            // Decouple self-dual alternation from `burst_idx % 4` so queue_high backpressure
            // never starves asymmetric hunter or asymmetric ruin to 0%.
            let mode_parity = if use_ruin {
                ruin_burst_idx
            } else {
                hunter_burst_idx
            };
            let walk_self_dual = match (is_even, ev_self_dual) {
                (false, _) | (true, SelfDualPolicy::Off) => false,
                (true, SelfDualPolicy::On) => elite.is_self_dual(),
                (true, SelfDualPolicy::Auto) => (mode_parity & 1) == 0 && elite.is_self_dual(),
            };
            let burst_seed = ev_base_seed
                ^ burst_idx.wrapping_mul(0xD1B5_4A32_D192_ED03)
                ^ cur_epoch.wrapping_mul(0x9E37_79B9_7F4A_7C15);

            let ecfg = EvolverConfig {
                n: elite.n,
                target_size: best_sz,
                max_depth,
                threads: n_ccd1,
                steps_per_restart: 20_000,
                max_restarts: 100_000,
                time_limit_secs: burst_secs,
                seed: burst_seed,
                cache_blocks: 8,
                diversity_pool_max: 512,
                prune_valid: true,
                stop_on_first_valid: false,
                self_dual_only: walk_self_dual,
                ..Default::default()
            };

            let (mode_label, res) = if use_ruin {
                let early_layers = 1 + ((ruin_burst_idx as usize) % 4); // rotate 1, 2, 3, 4 (includes L00)
                ruin_burst_idx += 1;
                let r = early_layer_ruin_recreate_with_control(
                    ruin_seed,
                    early_layers,
                    eff_slack.max(2),
                    &ecfg,
                    Some(Arc::clone(&ev_shared.stop_flag)),
                    Some(sink),
                );
                // Keep any trimmed/valid escape networks for subsequent bursts.
                for net in r.pool.iter().take(4) {
                    if net.size() <= best_sz + eff_slack
                        && max_depth.is_none_or(|md| net.depth() <= md)
                    {
                        let mut esc = ev_shared.escape_seeds.lock().unwrap_or_else(|e| e.into_inner());
                        if esc.len() >= 16 {
                            esc.pop_front();
                        }
                        esc.push_back(net.clone());
                    }
                }
                let label = if walk_self_dual { "ruin-sd" } else { "ruin" };
                (label, r)
            } else {
                hunter_burst_idx += 1;
                let r = sorter_hunter_walk_with_control(
                    &seeds,
                    &ecfg,
                    eff_slack,
                    Some(Arc::clone(&ev_shared.stop_flag)),
                    Some(sink),
                );
                // Seed future ruin bursts with distinct valid pools from hunter walks too.
                for net in r.pool.iter().rev().take(2) {
                    if net.size() <= best_sz && max_depth.is_none_or(|md| net.depth() <= md) {
                        let mut esc = ev_shared.escape_seeds.lock().unwrap_or_else(|e| e.into_inner());
                        if esc.len() >= 16 {
                            esc.pop_front();
                        }
                        esc.push_back(net.clone());
                    }
                }
                let label = if walk_self_dual {
                    "hunter-sd"
                } else {
                    "hunter"
                };
                (label, r)
            };

            let mut best_cand = recent_cand.lock().unwrap_or_else(|e| e.into_inner()).take();
            if let Some(ref b) = res.best {
                let depth_ok = max_depth.is_none_or(|md| b.depth() <= md);
                if depth_ok && (b.size() < best_sz || (b.size() == best_sz && b.depth() < best_dp)) {
                    let replace = best_cand
                        .as_ref()
                        .is_none_or(|prev| is_strict_improvement(b, prev));
                    if replace {
                        best_cand = Some(b.clone());
                    }
                }
            }
            let _ = ev_tx.send(EvolverBurstReport {
                epoch: epoch_at_start,
                target_idx,
                mode: mode_label,
                steps: res.stats.total_steps,
                elapsed_secs: res.stats.elapsed_secs,
                pool_size: res.stats.distinct_valid,
                basins_pushed: pushed_this_burst.load(Ordering::Relaxed),
                candidate: best_cand,
            });
            burst_idx += 1;
        }
    });

    // Spawn CCD0 continuous `N×1T` pinned incremental SAT-LNS worker pool.
    let seed_counter = Arc::new(AtomicU64::new(cfg.seed ^ 0xA5A5_5A5A_1234_5678));
    let mut ccd0_handles = Vec::with_capacity(n_ccd0);
    for tid in 0..n_ccd0 {
        let cpu = ccd0_cpus[tid % ccd0_cpus.len()];
        let w_shared = Arc::clone(&shared);
        let w_tx = win_tx.clone();
        let w_spans = layer_spans.clone();
        let w_policy = cfg.self_dual;
        let w_timeout_ms = cfg.win_timeout_ms;
        let w_seed_ctr = Arc::clone(&seed_counter);
        ccd0_handles.push(thread::spawn(move || {
            pin_current_thread_to_cpu(cpu);
            let mut selector = CegarSelector::new();
            while !w_shared.stop_flag.load(Ordering::Relaxed) && Instant::now() < deadline {
                if w_shared.pause_flag.load(Ordering::Relaxed) {
                    thread::sleep(Duration::from_millis(250));
                    continue;
                }
                let remaining_ms = deadline
                    .saturating_duration_since(Instant::now())
                    .as_millis() as u64;
                if remaining_ms < 250 {
                    break;
                }
                let Some(item) = w_shared.next_window(&w_spans, w_policy, &w_seed_ctr, max_window_k) else {
                    thread::sleep(Duration::from_millis(50));
                    continue;
                };
                if item.epoch != w_shared.epoch.load(Ordering::Acquire) {
                    continue;
                }
                let eff_timeout = w_timeout_ms.min(remaining_ms.max(250));
                let md_raw = w_shared.max_depth.load(Ordering::Acquire);
                let max_depth = (md_raw != u64::MAX).then_some(md_raw as usize);

                let wcfg = LnsConfig {
                    mode: LnsMode::ReduceSize { target_drop: 1 },
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: max_depth,
                    initial_seeds: 24,
                    batch_size: 12,
                    round_timeout_ms: eff_timeout,
                    portfolio_threads: 1,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: eff_timeout,
                    window_timeout_ms: eff_timeout,
                    seed: item.window.seed,
                    solver_profile_id: tid,
                    adaptive_cutoff: true,
                    warm_neutral_after_unsat_ms: Some(300),
                    warm_neutral_budget_ms: 300,
                    ..Default::default()
                };
                let res = optimize_window_with_selector(
                    &item.basin,
                    &item.window.geom,
                    &wcfg,
                    item.window.extra_layers,
                    item.window.self_dual,
                    &mut selector,
                );
                let _ = w_tx.send(WindowCompletion {
                    epoch: item.epoch,
                    target_idx: item.target_idx,
                    window_k: res.window_k,
                    solve_ms: res.telemetry.total_solve_ms,
                    clauses: res.telemetry.clauses,
                    cegar_rounds: res.telemetry.cegar_rounds,
                    status: res.status,
                    self_dual: item.window.self_dual,
                    candidate: res.network,
                });
            }
        }));
    }
    drop(win_tx);

    // Coordinator loop: real-time record verification, checkpointing, A2 control & Visualis flush.
    let mut last_ckpt = Instant::now();
    let mut last_rotate = Instant::now();
    let mut last_console = Instant::now();
    // Rolling 30-second burst window for smooth CCD1 Msteps/s (avoids hunter/ruin sawtooth).
    let mut recent_bursts: VecDeque<(Instant, u64, f64)> = VecDeque::new();
    let mut rolling_msteps_per_s = 0.0f64;
    let mut total_windows = 0u64;
    let mut total_unsat = 0u64;
    let mut total_timeouts = 0u64;
    let mut total_improved = 0u64;
    let mut total_neutral = 0u64;
    let mut total_evolver_moves = 0u64;
    let mut records_found = 0u64;
    let mut stopped_by_a2 = false;

    let handle_candidate_record = |cand: Network,
                                   t_idx: usize,
                                   active_idx: usize,
                                   origin: &str,
                                   states: &mut [TargetState],
                                   telemetry: &mut VisualisPublisher,
                                   shared: &Arc<SharedTargetControl>,
                                   records_found: &mut u64|
     -> bool {
        if t_idx >= states.len() {
            return false;
        }
        let cur_best = &states[t_idx].best;
        if !is_strict_improvement(&cand, cur_best) {
            return false;
        }
        let report = verify_record_double(&cand);
        if !report.valid {
            eprintln!(
                "REJECTED unverified candidate from {origin} for {}: {:?}",
                states[t_idx].target.id, report.error
            );
            telemetry.record_event(EventRow {
                time: now_utc_rfc3339(),
                event: "VERIFY_REJECTED".to_string(),
                detail: format!(
                    "{origin} candidate N{}L{}D{} rejected: {:?}",
                    cand.n,
                    cand.size(),
                    cand.depth(),
                    report.error
                ),
            });
            return false;
        }

        let elapsed = t_start.elapsed().as_secs_f64();
        let old_sz = states[t_idx].best.size();
        let old_dp = states[t_idx].best.depth();
        states[t_idx].best = cand.clone();
        states[t_idx].last_verify_ok = true;
        *records_found += 1;

        match write_marathon_checkpoint(
            &cfg.out_dir,
            &states[t_idx].target,
            &cand,
            &report,
            elapsed,
            true,
        ) {
            Ok((jp, tp, pp)) => {
                println!(
                    "*** NEW RECORD *** target={} origin={origin} size={}->{} (pub {}) depth={}->{} (pub {}) self_dual={} swar={:.2}ms scalar={:.2}ms saved={} txt={} proof={}",
                    states[t_idx].target.id,
                    old_sz,
                    cand.size(),
                    states[t_idx].target.published_size,
                    old_dp,
                    cand.depth(),
                    states[t_idx].target.published_depth,
                    cand.is_self_dual(),
                    report.swar_ms,
                    report.scalar_ms,
                    jp.display(),
                    tp.display(),
                    pp.display()
                );
            }
            Err(e) => {
                eprintln!("ERROR writing record checkpoint: {e}");
            }
        }

        telemetry.record_event(EventRow {
            time: now_utc_rfc3339(),
            event: "NEW_RECORD".to_string(),
            detail: format!(
                "{} {}->{} d{}->{} via {origin} (SWAR+scalar 2^N PASS, swar={:.1}ms scalar={:.1}ms)",
                states[t_idx].target.id,
                old_sz,
                cand.size(),
                old_dp,
                cand.depth(),
                report.swar_ms,
                report.scalar_ms
            ),
        });
        if t_idx == active_idx {
            shared.update_elite(
                &cand,
                &layer_spans,
                cfg.self_dual,
                cfg.seed ^ *records_found,
                max_window_k,
            );
        }
        true
    };

    loop {
        if a2.stop_requested() {
            stopped_by_a2 = true;
            shared.stop_flag.store(true, Ordering::Release);
            break;
        }
        if a2.session_dir.join(".a2/pause").exists() {
            shared.pause_flag.store(true, Ordering::Release);
            telemetry.record_event(EventRow {
                time: now_utc_rfc3339(),
                event: "A2_PAUSE".to_string(),
                detail: "Waiting for .a2/pause removal".to_string(),
            });
            try_flush_telemetry(telemetry, true, Some(MeasurementStatus::Running));
            if a2.check_control() == A2Control::Stop {
                stopped_by_a2 = true;
                shared.stop_flag.store(true, Ordering::Release);
                break;
            }
            shared.pause_flag.store(false, Ordering::Release);
            telemetry.record_event(EventRow {
                time: now_utc_rfc3339(),
                event: "A2_RESUME".to_string(),
                detail: "Resumed after .a2/pause cleared".to_string(),
            });
        }
        if Instant::now() >= deadline {
            shared.stop_flag.store(true, Ordering::Release);
            break;
        }

        // Wait briefly for next CCD0 window result, then drain any additional CCD0/CCD1 reports.
        let first_win = win_rx.recv_timeout(Duration::from_millis(400));
        let mut drained_wins = Vec::new();
        if let Ok(w) = first_win {
            drained_wins.push(w);
        }
        while let Ok(w) = win_rx.try_recv() {
            drained_wins.push(w);
        }
        let mut drained_evs = Vec::new();
        while let Ok(e) = ev_rx.try_recv() {
            drained_evs.push(e);
        }

        let mut progress_dirty = false;

        for e in drained_evs {
            if e.target_idx < states.len() {
                states[e.target_idx].evolver_moves += e.steps;
            }
            total_evolver_moves += e.steps;
            let now_inst = Instant::now();
            recent_bursts.push_back((now_inst, e.steps, e.elapsed_secs));
            while let Some(&(ts, _, _)) = recent_bursts.front() {
                if now_inst.duration_since(ts) > Duration::from_secs(30) && recent_bursts.len() > 1 {
                    recent_bursts.pop_front();
                } else {
                    break;
                }
            }
            let sum_steps: u64 = recent_bursts.iter().map(|x| x.1).sum();
            let sum_secs: f64 = recent_bursts.iter().map(|x| x.2).sum();
            rolling_msteps_per_s = (sum_steps as f64 / 1_000_000.0) / sum_secs.max(1e-6);
            let msteps = (e.steps as f64 / 1_000_000.0) / e.elapsed_secs.max(1e-6);
            let basin_rate = (e.basins_pushed as f64 * 60.0) / e.elapsed_secs.max(1e-6);
            progress_dirty = true;
            telemetry.record_marathon_evolver(MarathonEvolverSample {
                time: now_utc_rfc3339(),
                msteps_per_s: msteps,
                basin_rate_per_min: basin_rate,
                total_moves: total_evolver_moves as i64,
                unique_basins_fed: shared.queue.unique_fed() as i64,
                pool_size: e.pool_size as i64,
                mode: e.mode.to_string(),
            });
            if let Some(cand) = e.candidate
                && e.epoch == shared.epoch.load(Ordering::Acquire)
            {
                let _ = handle_candidate_record(
                    cand,
                    e.target_idx,
                    active_idx,
                    "CCD1-evolver",
                    &mut states,
                    telemetry,
                    &shared,
                    &mut records_found,
                );
            }
        }

        for w in drained_wins {
            if w.target_idx < states.len() {
                states[w.target_idx].windows += 1;
            }
            total_windows += 1;
            progress_dirty = true;
            match w.status {
                LnsStatus::Unsat => {
                    if w.target_idx < states.len() {
                        states[w.target_idx].unsat += 1;
                    }
                    total_unsat += 1;
                }
                LnsStatus::Timeout => {
                    if w.target_idx < states.len() {
                        states[w.target_idx].timeouts += 1;
                    }
                    total_timeouts += 1;
                }
                LnsStatus::Improved => {
                    if w.target_idx < states.len() {
                        states[w.target_idx].improved += 1;
                    }
                    total_improved += 1;
                    if let Some(cand) = w.candidate {
                        let _ = handle_candidate_record(
                            cand,
                            w.target_idx,
                            active_idx,
                            "CCD0-SAT-LNS",
                            &mut states,
                            telemetry,
                            &shared,
                            &mut records_found,
                        );
                    }
                }
                LnsStatus::Neutral => {
                    if let Some(cand) = w.candidate {
                        // Mandatory SWAR + scalar 2^N verification before accepting neutral jump!
                        let rep = verify_record_double(&cand);
                        if rep.valid && w.epoch == shared.epoch.load(Ordering::Acquire) {
                            if w.target_idx < states.len() {
                                states[w.target_idx].neutral += 1;
                                // Phase A also proved <= k-1 UNSAT before Phase B jumped neutrally.
                                states[w.target_idx].unsat += 1;
                            }
                            total_neutral += 1;
                            total_unsat += 1;
                            shared.feed_neutral_seed(&cand);
                            telemetry.record_event(EventRow {
                                time: now_utc_rfc3339(),
                                event: "NEUTRAL_JUMP".to_string(),
                                detail: format!(
                                    "{} neutral jump N{}L{}D{} (sd={}) double-verified & fed to CCD1+CCD0",
                                    states[w.target_idx].target.id,
                                    cand.n,
                                    cand.size(),
                                    cand.depth(),
                                    w.self_dual
                                ),
                            });
                        }
                    }
                }
                LnsStatus::Skipped => {}
            }
            telemetry.record_marathon_window(MarathonWindowSample {
                time: now_utc_rfc3339(),
                target: states[w.target_idx.min(states.len() - 1)].target.id.clone(),
                window_k: w.window_k as i64,
                solve_ms: w.solve_ms,
                clauses: w.clauses as i64,
                cegar_rounds: w.cegar_rounds as i64,
                status: format!("{:?}", w.status).to_ascii_uppercase(),
                self_dual: if w.self_dual {
                    "self-dual".to_string()
                } else {
                    "asymmetric".to_string()
                },
            });
        }

        // Rotate target when multiple targets are configured.
        if states.len() > 1 && last_rotate.elapsed() >= rotate_interval {
            active_idx = (active_idx + 1) % states.len();
            let seed = states[active_idx].best.clone();
            let max_d = Some(states[active_idx].target.published_depth);
            shared.switch_target(
                active_idx,
                &seed,
                max_d,
                &layer_spans,
                cfg.self_dual,
                cfg.seed.wrapping_add(total_windows),
                max_window_k,
            );
            telemetry.record_event(EventRow {
                time: now_utc_rfc3339(),
                event: "TARGET_ROTATE".to_string(),
                detail: format!("Switched active target to {}", states[active_idx].target.id),
            });
            last_rotate = Instant::now();
            progress_dirty = true;
        }

        // Periodic crash-safe checkpoint (every 5 min by default).
        if last_ckpt.elapsed() >= ckpt_interval {
            let elapsed = t_start.elapsed().as_secs_f64();
            for st in &mut states {
                let report = verify_record_double(&st.best);
                st.last_verify_ok = report.valid;
                if report.valid {
                    if let Err(e) = write_marathon_checkpoint(
                        &cfg.out_dir,
                        &st.target,
                        &st.best,
                        &report,
                        elapsed,
                        false,
                    ) {
                        eprintln!("checkpoint write warning for {}: {e}", st.target.id);
                    }
                }
            }
            telemetry.record_event(EventRow {
                time: now_utc_rfc3339(),
                event: "CHECKPOINT".to_string(),
                detail: format!(
                    "Periodic verified checkpoint saved to {} at {:.1}s",
                    cfg.out_dir.display(),
                    elapsed
                ),
            });
            last_ckpt = Instant::now();
        }

        // Flush live Visualis telemetry every `telemetry_secs` (default 3s, 2-5s cadence).
        if telemetry.should_publish() || (progress_dirty && telemetry.should_publish()) {
            let elapsed = t_start.elapsed().as_secs_f64();
            let unsat_per_min = if elapsed > 0.1 {
                (total_unsat as f64 * 60.0) / elapsed
            } else {
                0.0
            };
            let st = &states[active_idx];
            telemetry.record_marathon_progress(MarathonProgressPoint {
                time: now_utc_rfc3339(),
                elapsed_s: elapsed,
                best_size: Some(st.best.size() as i64),
                best_depth: Some(st.best.depth() as i64),
                delta_size: Some(st.best.size() as i64 - st.target.published_size as i64),
                unique_basins_fed: shared.queue.unique_fed() as i64,
                basins_consumed: shared.queue.basins_consumed() as i64,
                ccd1_msteps_per_sec: rolling_msteps_per_s,
                ccd0_unsat_per_min: unsat_per_min,
                windows_attempted: total_windows as i64,
                unsat_count: total_unsat as i64,
                sat_improved: total_improved as i64,
                neutral_jumps: total_neutral as i64,
                timeouts: total_timeouts as i64,
                queue_depth: shared.queue.len() as i64,
            });
            telemetry.set_scoreboard(build_scoreboard(&states));
            try_flush_telemetry(telemetry, false, Some(MeasurementStatus::Running));
        }

        if last_console.elapsed() >= Duration::from_secs(5) {
            let elapsed = t_start.elapsed().as_secs_f64();
            let st = &states[active_idx];
            println!(
                "[{:6.1}s] target={} best=L{}D{} (d={:+}) fed={} swept={} q={} ccd1={:.3}Mst/s sat_win={} unsat={} ({:.1}/m) to={} rec={}",
                elapsed,
                st.target.id,
                st.best.size(),
                st.best.depth(),
                st.best.size() as isize - st.target.published_size as isize,
                shared.queue.unique_fed(),
                shared.queue.basins_consumed(),
                shared.queue.len(),
                rolling_msteps_per_s,
                total_windows,
                total_unsat,
                if elapsed > 0.1 {
                    (total_unsat as f64 * 60.0) / elapsed
                } else {
                    0.0
                },
                total_timeouts,
                records_found
            );
            last_console = Instant::now();
        }
    }

    // Graceful shutdown: join CCD1 and CCD0 workers, drain tail completions, checkpoint & flush.
    shared.stop_flag.store(true, Ordering::Release);
    let _ = ev_handle.join();
    for h in ccd0_handles {
        let _ = h.join();
    }
    while let Ok(e) = ev_rx.try_recv() {
        if e.target_idx < states.len() {
            states[e.target_idx].evolver_moves += e.steps;
        }
        total_evolver_moves += e.steps;
        let now_inst = Instant::now();
        recent_bursts.push_back((now_inst, e.steps, e.elapsed_secs));
        let sum_steps: u64 = recent_bursts.iter().map(|x| x.1).sum();
        let sum_secs: f64 = recent_bursts.iter().map(|x| x.2).sum();
        rolling_msteps_per_s = (sum_steps as f64 / 1_000_000.0) / sum_secs.max(1e-6);
        let msteps = (e.steps as f64 / 1_000_000.0) / e.elapsed_secs.max(1e-6);
        let basin_rate = (e.basins_pushed as f64 * 60.0) / e.elapsed_secs.max(1e-6);
        telemetry.record_marathon_evolver(MarathonEvolverSample {
            time: now_utc_rfc3339(),
            msteps_per_s: msteps,
            basin_rate_per_min: basin_rate,
            total_moves: total_evolver_moves as i64,
            unique_basins_fed: shared.queue.unique_fed() as i64,
            pool_size: e.pool_size as i64,
            mode: e.mode.to_string(),
        });
        if let Some(cand) = e.candidate {
            let _ = handle_candidate_record(
                cand,
                e.target_idx,
                active_idx,
                "CCD1-evolver",
                &mut states,
                telemetry,
                &shared,
                &mut records_found,
            );
        }
    }
    while let Ok(w) = win_rx.try_recv() {
        if w.target_idx < states.len() {
            states[w.target_idx].windows += 1;
        }
        total_windows += 1;
        match w.status {
            LnsStatus::Unsat => {
                if w.target_idx < states.len() {
                    states[w.target_idx].unsat += 1;
                }
                total_unsat += 1;
            }
            LnsStatus::Timeout => {
                if w.target_idx < states.len() {
                    states[w.target_idx].timeouts += 1;
                }
                total_timeouts += 1;
            }
            LnsStatus::Improved => {
                if w.target_idx < states.len() {
                    states[w.target_idx].improved += 1;
                }
                total_improved += 1;
                if let Some(cand) = w.candidate {
                    let _ = handle_candidate_record(
                        cand,
                        w.target_idx,
                        active_idx,
                        "CCD0-SAT-LNS",
                        &mut states,
                        telemetry,
                        &shared,
                        &mut records_found,
                    );
                }
            }
            LnsStatus::Neutral => {
                if let Some(cand) = w.candidate {
                    if verify_record_double(&cand).valid {
                        if w.target_idx < states.len() {
                            states[w.target_idx].neutral += 1;
                            states[w.target_idx].unsat += 1;
                        }
                        total_neutral += 1;
                        total_unsat += 1;
                    }
                }
            }
            LnsStatus::Skipped => {}
        }
        telemetry.record_marathon_window(MarathonWindowSample {
            time: now_utc_rfc3339(),
            target: states[w.target_idx.min(states.len() - 1)].target.id.clone(),
            window_k: w.window_k as i64,
            solve_ms: w.solve_ms,
            clauses: w.clauses as i64,
            cegar_rounds: w.cegar_rounds as i64,
            status: format!("{:?}", w.status).to_ascii_uppercase(),
            self_dual: if w.self_dual {
                "self-dual".to_string()
            } else {
                "asymmetric".to_string()
            },
        });
    }

    let elapsed_s = t_start.elapsed().as_secs_f64();
    for st in &mut states {
        let report = verify_record_double(&st.best);
        st.last_verify_ok = report.valid;
        if report.valid {
            if let Err(e) = write_marathon_checkpoint(
                &cfg.out_dir,
                &st.target,
                &st.best,
                &report,
                elapsed_s,
                false,
            ) {
                eprintln!("final checkpoint warning for {}: {e}", st.target.id);
            }
        }
    }

    let unsat_per_min = if elapsed_s > 0.1 {
        (total_unsat as f64 * 60.0) / elapsed_s
    } else {
        0.0
    };
    let st = &states[active_idx];
    let term_status = if stopped_by_a2 {
        MeasurementStatus::Interrupted
    } else {
        MeasurementStatus::Completed
    };
    telemetry.record_marathon_progress(MarathonProgressPoint {
        time: now_utc_rfc3339(),
        elapsed_s,
        best_size: Some(st.best.size() as i64),
        best_depth: Some(st.best.depth() as i64),
        delta_size: Some(st.best.size() as i64 - st.target.published_size as i64),
        unique_basins_fed: shared.queue.unique_fed() as i64,
        basins_consumed: shared.queue.basins_consumed() as i64,
        ccd1_msteps_per_sec: rolling_msteps_per_s,
        ccd0_unsat_per_min: unsat_per_min,
        windows_attempted: total_windows as i64,
        unsat_count: total_unsat as i64,
        sat_improved: total_improved as i64,
        neutral_jumps: total_neutral as i64,
        timeouts: total_timeouts as i64,
        queue_depth: shared.queue.len() as i64,
    });
    telemetry.set_scoreboard(build_scoreboard(&states));
    telemetry.record_event(EventRow {
        time: now_utc_rfc3339(),
        event: if stopped_by_a2 {
            "A2_STOP".to_string()
        } else {
            "COMPLETED".to_string()
        },
        detail: format!(
            "elapsed={elapsed_s:.1}s windows={total_windows} unsat={total_unsat} ({unsat_per_min:.1}/min) timeouts={total_timeouts} fed={} swept={} evolver_moves={total_evolver_moves} records={records_found}",
            shared.queue.unique_fed(),
            shared.queue.basins_consumed()
        ),
    });
    try_flush_telemetry(telemetry, true, Some(term_status));

    println!(
        "marathon(split-ccd) DONE: elapsed={elapsed_s:.2}s windows={total_windows} unsat={total_unsat} ({unsat_per_min:.1}/m) timeouts={total_timeouts} improved={total_improved} neutral={total_neutral} basins_fed={} basins_swept={} early_prefixes={} evolver_moves={total_evolver_moves} ({:.3}Mst/s) records={records_found} stopped_by_a2={stopped_by_a2}",
        shared.queue.unique_fed(),
        shared.queue.basins_consumed(),
        shared.queue.distinct_early_prefixes(),
        if elapsed_s > 0.1 {
            (total_evolver_moves as f64 / 1_000_000.0) / elapsed_s
        } else {
            0.0
        }
    );

    if stopped_by_a2 {
        std::process::exit(A2_EXIT_STOPPED);
    }

    MarathonSummary {
        stopped_by_a2,
        elapsed_s,
        total_windows,
        total_unsat,
        total_timeouts,
        total_improved,
        total_neutral,
        unique_basins_fed: shared.queue.unique_fed(),
        total_evolver_moves,
        records_found,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::baselines::builtin_network;
    use crate::network::Comparator;

    #[test]
    fn test_double_verify_accepts_valid_and_rejects_broken() {
        let valid = builtin_network(6).unwrap();
        let rep = verify_record_double(&valid);
        assert!(rep.valid, "expected valid N=6 network to pass double verify: {:?}", rep.error);

        let mut broken = valid.clone();
        broken.comparators.pop();
        let bad = verify_record_double(&broken);
        assert!(!bad.valid, "expected broken N=6 network to fail double verify");
        assert!(bad.error.is_some());
    }

    #[test]
    fn test_basin_queue_dedup_and_bounded_eviction() {
        let n6 = builtin_network(6).unwrap();
        let q = BasinQueue::new(3);
        assert!(q.push_distinct(n6.clone()));
        assert!(!q.push_distinct(n6.clone()), "duplicate must be rejected");
        assert!(!q.push_distinct(n6.dual()), "dual duplicate must be rejected");
        assert_eq!(q.unique_fed(), 1);
        assert_eq!(q.len(), 1);

        // Add distinct larger valid networks and verify bounded FIFO eviction.
        for i in 0..4usize {
            let mut m = n6.clone();
            m.comparators.push(Comparator::new(0, (1 + (i % 5)) as u8));
            m.comparators.push(Comparator::new((i % 4) as u8, 5));
            let _ = q.push_distinct(m);
        }
        assert!(q.len() <= 3, "queue must stay bounded at cap=3");
        assert!(q.pop_freshest().is_some());
        assert_eq!(q.basins_consumed(), 1);
    }

    #[test]
    fn test_build_marathon_windows_even_vs_odd_self_dual_policy() {
        let n6 = builtin_network(6).unwrap();
        assert!(n6.is_self_dual());
        let w_auto_even = build_marathon_windows(&n6, &[3], SelfDualPolicy::Auto, 1, 0);
        assert!(w_auto_even.iter().any(|w| w.self_dual));
        assert!(w_auto_even.iter().any(|w| !w.self_dual));

        let w_off = build_marathon_windows(&n6, &[3], SelfDualPolicy::Off, 1, 0);
        assert!(w_off.iter().all(|w| !w.self_dual));

        let n5 = builtin_network(5).unwrap();
        let w_auto_odd = build_marathon_windows(&n5, &[3], SelfDualPolicy::Auto, 1, 0);
        assert!(!w_auto_odd.is_empty());
        assert!(
            w_auto_odd.iter().all(|w| !w.self_dual),
            "odd N must always force self_dual=false"
        );

        // Verify max_window_k filters large windows cleanly.
        let w_filtered = build_marathon_windows(&n6, &[3], SelfDualPolicy::Off, 1, 1);
        assert!(w_filtered.is_empty());
    }

    #[test]
    fn test_checkpoint_refuses_unverified_and_writes_verified() {
        let dir = std::env::temp_dir().join(format!("sortnet_mar_ckpt_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let n6 = builtin_network(6).unwrap();
        let target = MarathonTarget {
            id: "N6L12D5".to_string(),
            published_size: 13,
            published_depth: 6,
            initial_network: n6.clone(),
        };

        let mut bad_rep = verify_record_double(&n6);
        bad_rep.valid = false;
        bad_rep.error = Some("forced failure".to_string());
        assert!(write_marathon_checkpoint(&dir, &target, &n6, &bad_rep, 1.0, true).is_err());

        let good_rep = verify_record_double(&n6);
        let (jp, tp, pp) =
            write_marathon_checkpoint(&dir, &target, &n6, &good_rep, 1.5, true).unwrap();
        assert!(jp.exists());
        assert!(tp.exists());
        assert!(pp.exists());
        let proof = std::fs::read_to_string(&pp).unwrap();
        assert!(proof.contains("double_verify: PASS"));
        assert!(dir.join("best_N6L12D5.json").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_self_dual_policy_parse() {
        assert_eq!(SelfDualPolicy::parse("auto"), Some(SelfDualPolicy::Auto));
        assert_eq!(SelfDualPolicy::parse("on"), Some(SelfDualPolicy::On));
        assert_eq!(SelfDualPolicy::parse("off"), Some(SelfDualPolicy::Off));
        assert_eq!(SelfDualPolicy::parse("bogus"), None);
    }

    #[test]
    fn test_resolve_split_ccd_cpus_prevents_bwrap_oversubscription() {
        let single_fake = CpuTopology {
            total_logical_cpus: 32,
            ccds: vec![crate::topology::CoreGroup {
                id: 0,
                l3_size_bytes: 0,
                physical_cpus: (0..32).collect(),
                smt_siblings: Vec::new(),
            }],
            is_asymmetric_l3: false,
        };
        // Without explicit lists and no quota: cap to 16 total (8+8), never 32+32=64.
        let (c0, c1, src) = resolve_split_ccd_cpus(&single_fake, &[], &[], 0, 0, None);
        assert_eq!(src, "fallback-bounded");
        assert_eq!(c0.len(), 8);
        assert_eq!(c1.len(), 8);
        assert_eq!(c0, (0..8).collect::<Vec<_>>());
        assert_eq!(c1, (8..16).collect::<Vec<_>>());

        // With explicit CPU lists: honor them verbatim even when sysfs is missing.
        let (e0, e1, esrc) = resolve_split_ccd_cpus(
            &single_fake,
            &(0..8).collect::<Vec<_>>(),
            &(8..16).collect::<Vec<_>>(),
            0,
            0,
            Some(16),
        );
        assert_eq!(esrc, "explicit");
        assert_eq!(e0, (0..8).collect::<Vec<_>>());
        assert_eq!(e1, (8..16).collect::<Vec<_>>());
    }

    #[test]
    fn test_basin_signature_dual_invariant_on_asymmetric_networks() {
        // Odd-N asymmetric network: dual != self, yet basin_signature & early_prefix_signature
        // must be strictly dual-invariant and intra-layer commutation invariant.
        let n5 = builtin_network(5).unwrap();
        assert_ne!(
            n5.canonicalize_layers().comparators,
            n5.dual().canonicalize_layers().comparators,
            "expected N=5 builtin to be asymmetric"
        );
        assert_eq!(basin_signature(&n5), basin_signature(&n5.dual()));
        assert_eq!(early_prefix_signature(&n5), early_prefix_signature(&n5.dual()));

        // Reversing raw comparator order within layer 0 must not alter basin_signature.
        let mut perm_l0 = n5.clone();
        perm_l0.comparators.swap(0, 1);
        assert_eq!(basin_signature(&n5), basin_signature(&perm_l0));

        // Queue deduplicates asymmetric network with its dual.
        let q = BasinQueue::new(8);
        assert!(q.push_distinct(n5.clone()));
        assert!(!q.push_distinct(n5.dual()));
        assert_eq!(q.unique_fed(), 1);
    }

    #[test]
    fn test_build_marathon_windows_respects_max_window_k_without_sd_override() {
        let n6 = builtin_network(6).unwrap();
        assert!(n6.is_self_dual());
        // All 3L windows of N6L12D5 have k >= 5; max_window_k=4 must filter BOTH sd=T and sd=F!
        let w = build_marathon_windows(&n6, &[3], SelfDualPolicy::Auto, 42, 4);
        assert!(
            w.is_empty(),
            "max_window_k must apply strictly to self_dual=true without silent +8 override"
        );
    }

    #[test]
    fn test_next_window_single_flight_no_dropped_basins() {
        let n6 = builtin_network(6).unwrap();
        let queue = Arc::new(BasinQueue::new(32));
        // Push 5 distinct valid basins (seed + 4 slightly padded variants).
        assert!(queue.push_distinct(n6.clone()));
        for i in 0..4usize {
            let mut m = n6.clone();
            m.comparators.push(Comparator::new(0, (1 + i) as u8));
            assert!(queue.push_distinct(m));
        }
        assert_eq!(queue.len(), 5);

        let shared = Arc::new(SharedTargetControl {
            epoch: AtomicU64::new(1),
            active_target_idx: AtomicU64::new(0),
            elite_seed: Mutex::new(n6.clone()),
            escape_seeds: Mutex::new(VecDeque::new()),
            queue: Arc::clone(&queue),
            work_queue: Mutex::new(VecDeque::new()),
            refill_lock: Mutex::new(()),
            stop_flag: Arc::new(AtomicBool::new(false)),
            pause_flag: AtomicBool::new(false),
            best_size: AtomicU64::new(n6.size() as u64),
            best_depth: AtomicU64::new(n6.depth() as u64),
            max_depth: AtomicU64::new(n6.depth() as u64),
        });

        // Hammer next_window concurrently from 8 threads when work_queue starts empty:
        // exactly 1 basin should be popped from BasinQueue to refill work_queue (not 8!).
        let seed_ctr = Arc::new(AtomicU64::new(1));
        let barrier = Arc::new(std::sync::Barrier::new(8));
        let mut handles = Vec::new();
        for _ in 0..8 {
            let s = Arc::clone(&shared);
            let sc = Arc::clone(&seed_ctr);
            let b = Arc::clone(&barrier);
            handles.push(thread::spawn(move || {
                b.wait();
                s.next_window(&[3], SelfDualPolicy::Auto, &sc, 0)
            }));
        }
        let popped: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(popped.iter().all(|w| w.is_some()));
        // A single N6L12D5 basin generates 6 windows (3 sd=T + 3 sd=F), so 8 calls must
        // consume at most 2 basins (1st basin = 6 windows, 2nd basin = 2 windows), NEVER 8!
        let consumed = queue.basins_consumed();
        assert!(
            consumed <= 2,
            "single-flight refill must not discard basins under contention (consumed={consumed})"
        );
        assert_eq!(queue.len() as u64 + consumed, 5);
    }
}
