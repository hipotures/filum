//! Unattended multi-hour heterogeneous `split-ccd` record-hunting marathon engine.
//!
//! Architecture:
//! - **CCD1 (high-clock physical cores):** Continuously runs alternating SWAR
//!   `sorter_hunter_walk_with_control` and `early_layer_ruin_recreate_with_control` bursts,
//!   deduplicating distinct valid networks into a bounded 4D [`MapElitesArchive`] (descriptor:
//!   `log2|O(P3)|`, layer fill variance `fill_var`, 3-wire motif entropy `H3`, and reflection
//!   defect `flat_u`). Whenever CCD0 finds a strictly better network or verified neutral jump, it
//!   is fed back into the archive and CCD1 escape seeds.
//! - **CCD0 (largest L3 / 3D V-Cache physical cores):** Continuously runs `N×1T` pinned
//!   incremental CEGAR SAT-LNS workers (`3L`/`4L` Layer-encoded LPT windows, supporting both
//!   `ReduceSize` and reverse-direction `CompressDepth` `4L->3L` with `δ=0|+1` plus external
//!   Knuth TAOCP 5.3.4 Ex. 16 `{S_π}` suffix orbit expansion), pulling under-swept / fertile
//!   cells from the 4D MAP-Elites archive with single-flight `basins_consumed` accounting.
//! - **Coordinator thread:** Performs mandatory **double `2^N` verification** (SWAR + standalone
//!   scalar) on every candidate improvement or neutral jump before updating `best` or writing
//!   crash-safe atomic checkpoints, runs the automatic `N=20 -> N=19` single-wire projection
//!   watcher into `records_dir`, honors `.a2/pause` and `.a2/stop` (exit code `75`), and flushes
//!   live Visualis v1 telemetry every 2–5 seconds.

use std::collections::{HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use nodus::PinMode;

use crate::adaptive::{self, Mode, RetryQueue, Snapshot};
use crate::baselines::load_baselines_dir;
use crate::cegar_select::CegarSelector;
use crate::evolver::{
    EvolverConfig, NetworkSink, early_layer_ruin_recreate_with_control,
    sorter_hunter_walk_with_control,
};
use crate::lns_sat::{
    LateConeConfig, LnsConfig, LnsMode, LnsStatus, WindowEncoding, WindowGeometry,
    estimate_window_difficulty, generate_late_wire_cones, generate_layer_windows,
    optimize_window_controlled, optimize_window_with_selector,
};
use crate::network::{Comparator, MAX_SWAR_N, Network, SWAR_BASIS};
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

/// Optional Wave 2 Phase 5 (`P5b` late `WireSubset` cones) options for marathon runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MarathonP5Options {
    /// Append budgeted late-layer (`start_layer >= 5`, `cross <= 5`, `5..7L`) `WireSubset` cones
    /// after the fast `3L` pass on each basin (`P5b`).
    pub late_cones: bool,
    /// Maximum late cones appended per basin when `late_cones` is enabled.
    pub late_cones_max: usize,
}

impl Default for MarathonP5Options {
    fn default() -> Self {
        Self {
            late_cones: false,
            late_cones_max: 2,
        }
    }
}

/// Optimization objective for a continuous `split-ccd` marathon session.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum MarathonMode {
    /// Reduce comparator count while preserving `depth <= target_depth`.
    #[default]
    ReduceSize,
    /// Reverse-direction depth compression (e.g. `4L -> 3L`, `δ = 0 | +1`).
    /// Accepts strict depth drops with `size <= base_size + target_delta`, or size drops at
    /// equal/lower depth once within budget.
    CompressDepth { target_delta: isize },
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
    pub mode: MarathonMode,
    pub secs: u64,
    pub rotate_secs: u64,
    pub out_dir: PathBuf,
    pub records_dir: PathBuf,
    pub baselines_dir: PathBuf,
    pub win_timeout_ms: u64,
    pub escape_slack: usize,
    pub self_dual: SelfDualPolicy,
    pub max_queue: usize,
    pub telemetry_secs: f64,
    pub checkpoint_secs: u64,
    pub seed: u64,
    pub layer_spans: Vec<usize>,
    pub max_window_k: usize,
    pub knuth_orbit: usize,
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
    pub total_knuth_attempts: u64,
    pub total_knuth_hits: u64,
    pub unique_basins_fed: u64,
    pub basins_swept: u64,
    pub unique_cells_swept: usize,
    pub map_elites_cells: usize,
    pub map_elites_capacity: usize,
    pub projection_hits: u64,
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

/// 4D MAP-Elites structural descriptor (`< 0.5 ms`, 100% dual-invariant and intra-layer
/// commutation-invariant).
///
/// Grid dimensions: `4 (log2|O(P3)|) × 4 (fill_var) × 3 (H3) × (2 even | 3 odd sym defect)`
/// = `96` cells (even `N`) or `144` cells (odd `N`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct MapElitesDescriptor {
    pub log2_op3: f64,
    pub fill_var: f64,
    pub h3: f64,
    pub flat_u: usize,
    pub bin_op3: u8,
    pub bin_fill: u8,
    pub bin_h3: u8,
    pub bin_sym: u8,
    pub cell_index: usize,
    pub capacity: usize,
}

/// Returns total 4D MAP-Elites cell capacity (`96` for even `n`, `144` for odd `n`).
#[inline]
pub fn map_elites_capacity_for_n(n: usize) -> usize {
    let sym_bins = if (n & 1) == 0 { 2 } else { 3 };
    4 * 4 * 3 * sym_bins
}

/// Computes `log2|O(P3)|` exactly via connected-component factorization for every component
/// with `|C| <= 12` (covering all `Q2`, `3-sorter`, `G8`, `m=6`, `m=9` motifs in `< 0.05 ms`),
/// falling back to a fast deterministic dual-invariant SWAR sample for rare `|C| > 12` components.
fn fast_log2_op3(n: usize, l012: &[Vec<Comparator>]) -> f64 {
    if n == 0 {
        return 0.0;
    }
    if n > MAX_SWAR_N {
        return n as f64;
    }

    let mut parent = [0u8; MAX_SWAR_N];
    for (w, p) in parent[..n].iter_mut().enumerate() {
        *p = w as u8;
    }
    let find = |p: &mut [u8; MAX_SWAR_N], mut x: usize| -> usize {
        while p[x] as usize != x {
            let g = p[p[x] as usize];
            p[x] = g;
            x = g as usize;
        }
        x
    };

    let mut p3_comps: Vec<Comparator> = Vec::with_capacity(32);
    for layer in l012 {
        for &c in layer {
            p3_comps.push(c);
            let ra = find(&mut parent, c.i as usize);
            let rb = find(&mut parent, c.j as usize);
            if ra != rb {
                parent[rb] = ra as u8;
            }
        }
    }

    let mut comp_wires: Vec<Vec<usize>> = Vec::with_capacity(8);
    let mut root_to_cid = [usize::MAX; MAX_SWAR_N];
    for w in 0..n {
        let r = find(&mut parent, w);
        if root_to_cid[r] == usize::MAX {
            root_to_cid[r] = comp_wires.len();
            comp_wires.push(Vec::new());
        }
        comp_wires[root_to_cid[r]].push(w);
    }

    let mut wire_local = [0u8; MAX_SWAR_N];
    for wires in &comp_wires {
        for (li, &w) in wires.iter().enumerate() {
            wire_local[w] = li as u8;
        }
    }
    let mut comp_gates: Vec<Vec<Comparator>> = vec![Vec::new(); comp_wires.len()];
    for &c in &p3_comps {
        let cid = root_to_cid[find(&mut parent, c.i as usize)];
        comp_gates[cid].push(Comparator::new(
            wire_local[c.i as usize],
            wire_local[c.j as usize],
        ));
    }

    let mut log2_total = 0.0f64;
    let mut local_wires = [0u64; MAX_SWAR_N];
    let mut base_wires = [0u64; MAX_SWAR_N];
    let mut out_buf = [0u32; 64];

    for (cid, wires) in comp_wires.iter().enumerate() {
        let k = wires.len();
        if k == 0 {
            continue;
        }
        if k == 1 {
            log2_total += 1.0;
            continue;
        }
        let gates = &comp_gates[cid];
        if k <= 12 {
            // Exact dense bitset (max 2^12 = 4096 bits = 64 u64 words on stack).
            let mut bits = [0u64; 64];
            let chunks = if k >= 6 { 1usize << (k - 6) } else { 1 };
            let lanes = if k >= 6 { 64usize } else { 1usize << k };
            let basis_n = k.min(6);
            for ch in 0..chunks {
                for (w, &basis) in SWAR_BASIS[..basis_n].iter().enumerate() {
                    local_wires[w] = basis;
                }
                if k > 6 {
                    for (w, slot) in local_wires[6..k].iter_mut().enumerate() {
                        *slot = 0u64.wrapping_sub(((ch >> w) & 1) as u64);
                    }
                }
                for &g in gates {
                    g.apply_swar(&mut local_wires);
                }
                out_buf.fill(0);
                for (w, &wb) in local_wires[..k].iter().enumerate() {
                    let mut b = wb;
                    if lanes < 64 {
                        b &= (1u64 << lanes) - 1;
                    }
                    let mask = 1u32 << w;
                    while b != 0 {
                        let lane = b.trailing_zeros() as usize;
                        out_buf[lane] |= mask;
                        b &= b - 1;
                    }
                }
                for &v in &out_buf[..lanes] {
                    bits[(v as usize) >> 6] |= 1u64 << (v & 63);
                }
            }
            let exact_cnt: u32 = bits.iter().map(|w| w.count_ones()).sum();
            log2_total += (exact_cnt.max(1) as f64).log2();
        } else {
            // Deterministic dual-closed 1024-vector SWAR proxy for giant components (|C| > 12).
            let mut seen = HashSet::with_capacity(512);
            let mask_k = if k >= 32 { !0u32 } else { (1u32 << k) - 1 };
            for ch in 0..8u64 {
                let mut z = ch.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                for slot in base_wires[..k].iter_mut() {
                    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    let mut x = z;
                    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                    *slot = x ^ (x >> 31);
                }
                for pass in 0..2u8 {
                    if pass == 0 {
                        local_wires[..k].copy_from_slice(&base_wires[..k]);
                    } else {
                        for w in 0..k {
                            local_wires[w] = !base_wires[k - 1 - w];
                        }
                    }
                    for &g in gates {
                        g.apply_swar(&mut local_wires);
                    }
                    out_buf.fill(0);
                    for (w, &wb) in local_wires[..k].iter().enumerate() {
                        let mut b = wb;
                        let mask = 1u32 << w;
                        while b != 0 {
                            let lane = b.trailing_zeros() as usize;
                            out_buf[lane] |= mask;
                            b &= b - 1;
                        }
                    }
                    for &v in &out_buf {
                        seen.insert(v & mask_k);
                    }
                }
            }
            let sample_uniq = seen.len().max(1) as f64;
            let ratio = sample_uniq / 1024.0;
            let est_log = sample_uniq.log2() + (k as f64 - 10.0) * (0.45 * ratio.max(0.1)).min(0.65);
            log2_total += est_log.max(1.0);
        }
    }
    log2_total
}

/// Computes the fast (`< 0.5 ms`), deterministic, dual-invariant 4D MAP-Elites descriptor for `net`.
pub fn compute_map_elites_descriptor(net: &Network) -> MapElitesDescriptor {
    let n = net.n;
    let canon = net.canonical_form_with_dual();
    let layers = canon.layers();

    // 1. Exact/proxy log2|O(P3)| over the first 3 ASAP layers.
    let l012_end = layers.len().min(3);
    let log2_op3 = fast_log2_op3(n, &layers[..l012_end]);
    let bin_op3: u8 = if n >= 17 {
        if log2_op3 < 10.65 {
            0
        } else if log2_op3 < 11.15 {
            1
        } else if log2_op3 < 11.45 {
            2
        } else {
            3
        }
    } else {
        let ratio = log2_op3 / (n.max(1) as f64);
        if ratio < 0.52 {
            0
        } else if ratio < 0.58 {
            1
        } else if ratio < 0.64 {
            2
        } else {
            3
        }
    };

    // 2. Population variance of ASAP layer sizes.
    let fill_var = if layers.is_empty() {
        0.0
    } else {
        let mean = layers.iter().map(Vec::len).sum::<usize>() as f64 / (layers.len() as f64);
        layers
            .iter()
            .map(|l| {
                let d = l.len() as f64 - mean;
                d * d
            })
            .sum::<f64>()
            / (layers.len() as f64)
    };
    let bin_fill: u8 = if fill_var < 0.90 {
        0
    } else if fill_var < 1.15 {
        1
    } else if fill_var < 1.70 {
        2
    } else {
        3
    };

    // 3. 3-wire adjacent-layer interaction motif entropy H3 (bits), zero HashMap overhead.
    let mut triples: Vec<u32> = Vec::with_capacity(canon.size() * 2);
    for pair in layers.windows(2) {
        for &g1 in &pair[0] {
            for &g2 in &pair[1] {
                if g1 == g2 {
                    continue;
                }
                let shared = g1.i == g2.i || g1.i == g2.j || g1.j == g2.i || g1.j == g2.j;
                if !shared {
                    continue;
                }
                let mut w = [g1.i, g1.j, g2.i, g2.j];
                w.sort_unstable();
                // Extract the 3 distinct wires in ascending order.
                let (a, b, c) = if w[0] == w[1] {
                    (w[0], w[2], w[3])
                } else if w[1] == w[2] {
                    (w[0], w[1], w[3])
                } else {
                    (w[0], w[1], w[2])
                };
                triples.push(((a as u32) << 16) | ((b as u32) << 8) | (c as u32));
            }
        }
    }
    let h3 = if triples.is_empty() {
        0.0
    } else {
        triples.sort_unstable();
        let total = triples.len() as f64;
        let mut ent = 0.0f64;
        let mut run = 1usize;
        for i in 1..=triples.len() {
            if i < triples.len() && triples[i] == triples[i - 1] {
                run += 1;
            } else {
                let p = (run as f64) / total;
                ent -= p * p.log2();
                run = 1;
            }
        }
        ent
    };
    let bin_h3: u8 = if n >= 17 {
        if h3 < 6.50 {
            0
        } else if h3 < 6.88 {
            1
        } else {
            2
        }
    } else if h3 < 2.5 {
        0
    } else if h3 < 4.0 {
        1
    } else {
        2
    };

    // 4. Flat reflection-symmetry defect `flat_u` (unmatched comparators under mirror).
    let mut keys: Vec<u16> = Vec::with_capacity(canon.size());
    let mut flat_u = 0usize;
    if !canon.comparators.is_empty() {
        for &c in &canon.comparators {
            keys.push(((c.i as u16) << 8) | (c.j as u16));
        }
        keys.sort_unstable();
        let mut dual_keys: Vec<u16> = canon
            .comparators
            .iter()
            .map(|c| {
                let d = c.reverse_wires(n);
                ((d.i as u16) << 8) | (d.j as u16)
            })
            .collect();
        dual_keys.sort_unstable();
        let (mut i, mut j) = (0usize, 0usize);
        let mut matched = 0usize;
        while i < keys.len() && j < dual_keys.len() {
            if keys[i] == dual_keys[j] {
                matched += 1;
                i += 1;
                j += 1;
            } else if keys[i] < dual_keys[j] {
                i += 1;
            } else {
                j += 1;
            }
        }
        flat_u = canon.size() - matched;
    }

    let (sym_bins, bin_sym) = if (n & 1) == 0 {
        let is_sd = flat_u == 0 && canon.is_self_dual();
        (2usize, if is_sd { 0u8 } else { 1u8 })
    } else if flat_u <= 25 {
        (3usize, 0u8)
    } else if flat_u <= 30 {
        (3usize, 1u8)
    } else {
        (3usize, 2u8)
    };

    let capacity = 4 * 4 * 3 * sym_bins;
    let cell_index =
        (((bin_op3 as usize * 4) + bin_fill as usize) * 3 + bin_h3 as usize) * sym_bins
            + bin_sym as usize;

    MapElitesDescriptor {
        log2_op3,
        fill_var,
        h3,
        flat_u,
        bin_op3,
        bin_fill,
        bin_h3,
        bin_sym,
        cell_index,
        capacity,
    }
}

struct MapElitesCell {
    elite: Network,
    signature: u64,
    descriptor: MapElitesDescriptor,
    /// Primary fitness `(size, depth)`.
    score_primary: (usize, usize),
    /// Tie-breaker: lower `log2|O(P3)|` implies faster early compression.
    tie_op3: f64,
    sweeps: u64,
    fertility: u64,
    dirty: bool,
    inserted_seq: u64,
    last_swept_seq: u64,
}

/// Compact 4D MAP-Elites Quality-Diversity archive connecting CCD1 evolver and CCD0 neutral
/// jumps to CCD0 SAT-LNS workers (`96` cells for even `N`, `144` cells for odd `N`).
///
/// Prioritizes under-swept / high-fertility cells (including verified neutral jumps) while
/// preserving exact single-flight `basins_consumed` accounting.
pub struct MapElitesArchive {
    capacity: usize,
    inner: Mutex<MapElitesInner>,
    unique_fed: AtomicU64,
    consumed: AtomicU64,
}

struct MapElitesInner {
    cells: Vec<Option<MapElitesCell>>,
    seen: HashSet<u64>,
    early_prefixes: HashSet<u64>,
    max_seen: usize,
    insert_seq: u64,
    sweep_seq: u64,
}

impl MapElitesArchive {
    pub fn new(n: usize) -> Self {
        let capacity = map_elites_capacity_for_n(n);
        Self {
            capacity,
            inner: Mutex::new(MapElitesInner {
                cells: (0..capacity).map(|_| None).collect(),
                seen: HashSet::new(),
                early_prefixes: HashSet::new(),
                max_seen: 250_000,
                insert_seq: 0,
                sweep_seq: 0,
            }),
            unique_fed: AtomicU64::new(0),
            consumed: AtomicU64::new(0),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Resets archive cells and dedup table with a fresh seed (used on target switch or new record).
    pub fn reset_with_seed(&self, seed: &Network) {
        let sig = basin_signature(seed);
        let pfx = early_prefix_signature(seed);
        let desc = compute_map_elites_descriptor(seed);
        let mut g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        for c in &mut g.cells {
            *c = None;
        }
        g.seen.clear();
        g.early_prefixes.clear();
        g.seen.insert(sig);
        g.early_prefixes.insert(pfx);
        g.insert_seq += 1;
        let idx = desc.cell_index.min(self.capacity.saturating_sub(1));
        g.cells[idx] = Some(MapElitesCell {
            score_primary: (seed.size(), seed.depth()),
            elite: seed.clone(),
            signature: sig,
            descriptor: desc,
            tie_op3: desc.log2_op3,
            sweeps: 0,
            fertility: 1,
            dirty: true,
            inserted_seq: g.insert_seq,
            last_swept_seq: 0,
        });
        self.unique_fed.fetch_add(1, Ordering::Relaxed);
    }

    /// Inserts a distinct CCD1 discovery into its 4D MAP-Elites cell (lock-free descriptor/hashing).
    pub fn push_distinct(&self, net: Network) -> bool {
        self.push_distinct_with_origin(net, false)
    }

    /// Inserts a double-verified CCD0 neutral jump with boosted fertility & dirty priority.
    pub fn push_neutral(&self, net: Network) -> bool {
        self.push_distinct_with_origin(net, true)
    }

    fn push_distinct_with_origin(&self, net: Network, is_neutral: bool) -> bool {
        let sig = basin_signature(&net);
        let pfx = early_prefix_signature(&net);
        let desc = compute_map_elites_descriptor(&net);
        let idx = desc.cell_index.min(self.capacity.saturating_sub(1));
        let score = (net.size(), net.depth());

        let mut g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        if g.seen.len() >= g.max_seen {
            let active: Vec<u64> = g
                .cells
                .iter()
                .filter_map(|c| c.as_ref().map(|e| e.signature))
                .collect();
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

        g.insert_seq += 1;
        let seq = g.insert_seq;
        let fert_add = if is_neutral { 2 } else { 1 };
        let replaced = match g.cells[idx].as_mut() {
            None => {
                g.cells[idx] = Some(MapElitesCell {
                    elite: net,
                    signature: sig,
                    descriptor: desc,
                    score_primary: score,
                    tie_op3: desc.log2_op3,
                    sweeps: 0,
                    fertility: fert_add,
                    dirty: true,
                    inserted_seq: seq,
                    last_swept_seq: 0,
                });
                true
            }
            Some(inc) => {
                let strictly_better = score < inc.score_primary;
                let better_tie = score == inc.score_primary && desc.log2_op3 < inc.tie_op3 - 1e-4;
                let refresh_swept = score == inc.score_primary && (is_neutral || inc.sweeps > 0);
                if strictly_better || better_tie || refresh_swept {
                    inc.elite = net;
                    inc.signature = sig;
                    inc.descriptor = desc;
                    inc.score_primary = score;
                    inc.tie_op3 = desc.log2_op3;
                    inc.fertility = inc.fertility.saturating_add(fert_add);
                    inc.dirty = true;
                    inc.inserted_seq = seq;
                    true
                } else {
                    false
                }
            }
        };

        if replaced {
            self.unique_fed.fetch_add(1, Ordering::Relaxed);
        }
        replaced
    }

    /// Selects the highest-priority cell for CCD0 sweeping:
    /// 1. Unswept/dirty cells first (preferring higher fertility / neutral jumps, then better
    ///    `(size, depth)`, lower `log2|O(P3)|`, newest insert).
    /// 2. Otherwise least-swept cell round-robin (oldest `last_swept_seq` tie-break).
    ///
    /// Increments both the cell's `sweeps` counter and exact global `basins_consumed` by 1.
    pub fn pop_next_basin(&self) -> Option<Network> {
        let mut g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let mut best_idx: Option<usize> = None;

        for (idx, slot) in g.cells.iter().enumerate() {
            let Some(cell) = slot.as_ref() else {
                continue;
            };
            let take = match best_idx {
                None => true,
                Some(bidx) => {
                    let best = g.cells[bidx].as_ref().unwrap();
                    match (cell.dirty, best.dirty) {
                        (true, false) => true,
                        (false, true) => false,
                        (true, true) => {
                            // Prefer never-swept empty cells, then higher fertility, better score, lower O(P3).
                            (cell.sweeps == 0, cell.fertility, std::cmp::Reverse(cell.score_primary), (best.tie_op3 * 1000.0) as i64, cell.inserted_seq)
                                > (best.sweeps == 0, best.fertility, std::cmp::Reverse(best.score_primary), (cell.tie_op3 * 1000.0) as i64, best.inserted_seq)
                        }
                        (false, false) => {
                            // Least-swept round-robin across occupied cells.
                            (cell.sweeps, cell.last_swept_seq, cell.score_primary)
                                < (best.sweeps, best.last_swept_seq, best.score_primary)
                        }
                    }
                }
            };
            if take {
                best_idx = Some(idx);
            }
        }

        let bidx = best_idx?;
        g.sweep_seq += 1;
        let sw_seq = g.sweep_seq;
        let cell = g.cells[bidx].as_mut()?;
        cell.sweeps = cell.sweeps.saturating_add(1);
        cell.dirty = false;
        cell.last_swept_seq = sw_seq;
        self.consumed.fetch_add(1, Ordering::Relaxed);
        Some(cell.elite.clone())
    }

    pub fn occupied_cells(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .cells
            .iter()
            .filter(|c| c.is_some())
            .count()
    }

    pub fn dirty_len(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .cells
            .iter()
            .filter(|c| c.as_ref().is_some_and(|e| e.dirty))
            .count()
    }

    pub fn unique_fed(&self) -> u64 {
        self.unique_fed.load(Ordering::Relaxed)
    }

    pub fn basins_consumed(&self) -> u64 {
        self.consumed.load(Ordering::Relaxed)
    }

    /// Distinct occupied cells fetched since the last archive reset. Replacing
    /// an elite preserves the cell's sweep count.
    pub fn unique_cells_swept(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .cells
            .iter()
            .flatten()
            .filter(|cell| cell.sweeps > 0)
            .count()
    }

    pub fn distinct_early_prefixes(&self) -> usize {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .early_prefixes
            .len()
    }

    /// Returns `(sweeps, fertility, dirty)` for `cell_index` if occupied.
    pub fn cell_stats(&self, cell_index: usize) -> Option<(u64, u64, bool)> {
        let g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        g.cells
            .get(cell_index)
            .and_then(|c| c.as_ref())
            .map(|c| (c.sweeps, c.fertility, c.dirty))
    }

    /// Returns the stored descriptor for `cell_index` if occupied.
    pub fn cell_descriptor(&self, cell_index: usize) -> Option<MapElitesDescriptor> {
        let g = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        g.cells
            .get(cell_index)
            .and_then(|c| c.as_ref())
            .map(|c| c.descriptor)
    }
}

/// Verified single-wire deletion projection improvement (`N -> N-1`).
#[derive(Clone, Debug)]
pub struct WireProjectionHit {
    pub wire: usize,
    pub fixed_one: bool,
    pub network: Network,
    pub report: DoubleVerifyReport,
    pub baseline_size: usize,
    pub baseline_depth: usize,
    pub checkpoint_paths: Option<(PathBuf, PathBuf, PathBuf)>,
}

/// Returns `true` iff `net` should trigger the automatic `N20 -> N19` single-wire projection watcher.
///
/// Triggers for any `N=20` network that is a new best, or satisfies `size <= 91 && depth <= 12`,
/// or `size <= 92 && depth <= 11`.
#[inline]
pub fn should_run_n20_projection_watch(net: &Network, is_new_best: bool) -> bool {
    net.n == 20
        && (is_new_best
            || (net.size() <= 91 && net.depth() <= 12)
            || (net.size() <= 92 && net.depth() <= 11))
}

/// Loads `(size, depth)` baseline thresholds for `target_n` from `baselines_dir`
/// (falls back to known Dec 2026 `N=19` thresholds `[(85, 12), (86, 11)]` when unavailable).
pub fn load_projection_thresholds(baselines_dir: &Path, target_n: usize) -> Vec<(usize, usize)> {
    if let Ok(entries) = load_baselines_dir(baselines_dir) {
        let found: Vec<(usize, usize)> = entries
            .iter()
            .filter(|e| e.n == target_n)
            .map(|e| (e.claimed_size, e.claimed_depth))
            .collect();
        if !found.is_empty() {
            return found;
        }
    }
    if target_n == 19 {
        vec![(85, 12), (86, 11)]
    } else {
        Vec::new()
    }
}

/// Evaluates all `2 * source_net.n` single-wire deletions (`fix=0` and `fix=1`) with dead and
/// redundant comparator pruning, compares each projected `(n-1)`-channel network against
/// `thresholds` (`(baseline_size, baseline_depth)`), double-verifies (`verify_record_double`)
/// every improvement, and atomically checkpoints verified hits to `records_dir` (when `Some`).
pub fn check_single_wire_projections(
    source_net: &Network,
    thresholds: &[(usize, usize)],
    records_dir: Option<&Path>,
    target_prefix: &str,
    elapsed_s: f64,
) -> Vec<WireProjectionHit> {
    if source_net.n < 2 || thresholds.is_empty() {
        return Vec::new();
    }
    let mut hits = Vec::new();
    let mut seen_proj: HashSet<u64> = HashSet::new();

    for wire in 0..source_net.n {
        for fixed_one in [false, true] {
            let raw = source_net.project_wire(wire, fixed_one);
            let (proj, _) = raw.prune_redundant();
            let s = proj.size();
            let d = proj.depth();

            let matched_baseline = thresholds.iter().copied().find(|&(bs, bd)| {
                (d == bd && s < bs) || (d < bd && s <= bs)
            });
            let Some((bs, bd)) = matched_baseline else {
                continue;
            };
            let fp = proj.dual_canonical_fingerprint();
            if !seen_proj.insert(fp) {
                continue;
            }
            let report = verify_record_double(&proj);
            if !report.valid {
                continue;
            }
            let ckpt_paths = records_dir.and_then(|dir| {
                let target_id = format!(
                    "{target_prefix}_proj_w{wire}_c{}",
                    u8::from(fixed_one)
                );
                let target = MarathonTarget {
                    id: target_id,
                    published_size: bs,
                    published_depth: bd,
                    initial_network: proj.clone(),
                };
                write_marathon_checkpoint(dir, &target, &proj, &report, elapsed_s, true).ok()
            });
            hits.push(WireProjectionHit {
                wire,
                fixed_one,
                network: proj,
                report,
                baseline_size: bs,
                baseline_depth: bd,
                checkpoint_paths: ckpt_paths,
            });
        }
    }
    hits
}

/// Checks if `a` strictly improves over `b` (`size` first, then `depth`).
#[inline]
pub fn is_strict_improvement(a: &Network, b: &Network) -> bool {
    a.size() < b.size() || (a.size() == b.size() && a.depth() < b.depth())
}

/// Mode-aware marathon improvement check.
///
/// - `ReduceSize`: smaller size, or equal size with strictly smaller depth.
/// - `CompressDepth { target_delta }`: requires `cand.size() <= base_size + target_delta`, and
///   accepts strictly smaller depth OR equal depth with strictly smaller size.
#[inline]
pub fn is_marathon_improvement(
    cand: &Network,
    current_best: &Network,
    mode: MarathonMode,
    base_size: usize,
) -> bool {
    match mode {
        MarathonMode::ReduceSize => is_strict_improvement(cand, current_best),
        MarathonMode::CompressDepth { target_delta } => {
            let max_allowed = ((base_size as isize) + target_delta).max(0) as usize;
            if cand.size() > max_allowed {
                return false;
            }
            cand.depth() < current_best.depth()
                || (cand.depth() == current_best.depth() && cand.size() < current_best.size())
        }
    }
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
    out.push_str(&format!("# filum {kind_label} — {target_id}\n"));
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
        "filum split-ccd marathon (SWAR+scalar 2^N verified record)".to_string()
    } else {
        "filum split-ccd marathon (SWAR+scalar 2^N verified checkpoint)".to_string()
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
            wires,
        } => {
            let start = (*start_layer).min(layers.len());
            let end = (*end_layer).min(layers.len());
            if start >= end {
                0
            } else {
                let mut inside = 0usize;
                for layer in &layers[start..end] {
                    for &c in layer {
                        if wires.contains(&c.i) && wires.contains(&c.j) {
                            inside += 1;
                        }
                    }
                }
                inside
            }
        }
    }
}

/// Builds prioritized LPT SAT-LNS window items for one basin network (default `ReduceSize`).
pub fn build_marathon_windows(
    net: &Network,
    layer_spans: &[usize],
    policy: SelfDualPolicy,
    base_seed: u64,
    max_window_k: usize,
) -> Vec<ScheduledWindow> {
    build_marathon_windows_for_mode(
        net,
        layer_spans,
        policy,
        base_seed,
        max_window_k,
        MarathonMode::ReduceSize,
    )
}

/// Builds prioritized LPT SAT-LNS window items for one basin network and [`MarathonMode`].
///
/// - For even `N` with [`SelfDualPolicy::Auto`], schedules BOTH `self_dual=true` (fast)
///   and `self_dual=false` (asymmetric) sweeps so non-symmetric records are never missed.
/// - For odd `N`, always forces `self_dual=false`.
/// - When `max_window_k > 0`, enforces `k <= max_window_k` strictly (no silent `+8` override).
/// - In [`MarathonMode::CompressDepth`], prioritizes pigeonhole-feasible sparse middle waists
///   (`k + target_delta <= max_layers * (active_w / 2)`).
pub fn build_marathon_windows_for_mode(
    net: &Network,
    layer_spans: &[usize],
    policy: SelfDualPolicy,
    base_seed: u64,
    max_window_k: usize,
    mode: MarathonMode,
) -> Vec<ScheduledWindow> {
    build_marathon_windows_full(
        net,
        layer_spans,
        policy,
        base_seed,
        max_window_k,
        mode,
        MarathonP5Options::default(),
    )
}

/// Full window builder accepting [`MarathonP5Options`] (`P5a` odd-`N` near-self-dual).
pub fn build_marathon_windows_full(
    net: &Network,
    layer_spans: &[usize],
    policy: SelfDualPolicy,
    base_seed: u64,
    max_window_k: usize,
    mode: MarathonMode,
    p5: MarathonP5Options,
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
            if matches!(mode, MarathonMode::CompressDepth { .. }) && span < 2 {
                continue;
            }
            for geom in generate_layer_windows(net, span) {
                let k = estimate_window_k(&layers, &geom);
                if k > k_limit {
                    continue;
                }
                let mut priority = estimate_window_difficulty(net, &geom, 0);
                // Prioritize fast self-dual sweeps ahead of full asymmetric sweeps.
                if sd {
                    priority = priority.saturating_add(1 << 20);
                }
                match mode {
                    MarathonMode::ReduceSize => {
                        // Favor 3L slightly ahead of 4L for quicker UNSAT/hit feedback.
                        if span == 3 {
                            priority = priority.saturating_add(1 << 16);
                        }
                    }
                    MarathonMode::CompressDepth { target_delta } => {
                        let max_layers = span - 1;
                        let max_full_cap = max_layers * (net.n / 2);
                        let req_k = ((k as isize) + target_delta).max(0) as usize;
                        // Count active wires in this window for pigeonhole feasibility ranking.
                        let mut w_mask = 0u64;
                        if let WindowGeometry::LayerSlice {
                            start_layer,
                            num_layers,
                        } = geom
                        {
                            let s = start_layer.min(layers.len());
                            let e = s.saturating_add(num_layers).min(layers.len());
                            for layer in &layers[s..e] {
                                for &c in layer {
                                    w_mask |= 1u64 << (c.i as usize);
                                    w_mask |= 1u64 << (c.j as usize);
                                }
                            }
                        }
                        let active_w = (w_mask.count_ones() as usize).max(2);
                        let own_cap = max_layers * (active_w / 2);
                        if req_k <= own_cap {
                            // Prime sparse waist: fits strictly inside its own active wires!
                            priority = priority.saturating_add(1 << 24);
                            let slack = own_cap.saturating_sub(req_k) as u64;
                            priority = priority.saturating_add(slack * 2048);
                        } else if req_k <= max_full_cap {
                            priority = priority.saturating_add(1 << 18);
                        }
                        // Prefer 4L -> 3L compression first.
                        if span == 4 {
                            priority = priority.saturating_add(1 << 16);
                        }
                        // Slightly prefer smaller/sparser k on ties (e.g. L3..6, L4..7 k=26).
                        priority = priority.saturating_add((64usize.saturating_sub(k.min(64)) as u64) * 512);
                    }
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

    // P5b: Append budgeted late-layer low-crossing WireSubset cones (`L5..end`, `cross <= 5`)
    // at strictly lower priority than the fast `3L` pass so every basin gets its fast sweep first.
    if p5.late_cones && p5.late_cones_max > 0 && matches!(mode, MarathonMode::ReduceSize) {
        let cone_cfg = LateConeConfig {
            max_cones: p5.late_cones_max,
            ..LateConeConfig::default()
        };
        let cones = generate_late_wire_cones(net, &cone_cfg);
        let cone_k_limit = if max_window_k == 0 {
            usize::MAX
        } else {
            max_window_k.max(28)
        };
        let total_cones = cones.len();
        for (idx, geom) in cones.into_iter().enumerate() {
            let k = estimate_window_k(&layers, &geom);
            if k == 0 || k > cone_k_limit {
                continue;
            }
            out.push(ScheduledWindow {
                geom,
                extra_layers: 0,
                self_dual: false,
                seed: base_seed.wrapping_add(seq.wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                priority: (total_cones - idx) as u64,
            });
            seq += 1;
        }
    }

    // Highest priority first (LPT / sparse-waist + self-dual fast sweep first; late cones last).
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

/// Reserve a longer probe for a self-dual three-layer waist with three
/// layers of suffix. Knuth orbit time can otherwise exclude this window.
fn neutral_budget_ms(
    window: &ScheduledWindow,
    depth: usize,
    solve_ms: f64,
    remaining_ms: u64,
) -> Option<u64> {
    let WindowGeometry::LayerSlice { start_layer, num_layers } = window.geom else {
        return None;
    };
    if remaining_ms < 350 {
        return None;
    }
    let budget = if window.self_dual && num_layers == 4 && start_layer + 6 == depth {
        1_200
    } else if solve_ms <= 500.0 {
        280
    } else {
        return None;
    };
    Some(budget.min(remaining_ms - 50))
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
    is_cone: bool,
    knuth_attempts: usize,
    knuth_hit: bool,
    /// Optional follow-up neutral jump discovered at current depth after a fast `CompressDepth` UNSAT.
    neutral_followup: Option<Network>,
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
    queue: Arc<MapElitesArchive>,
    work_queue: Mutex<VecDeque<WindowWorkItem>>,
    /// Single-flight refill guard: prevents concurrent CCD0 workers from popping and
    /// discarding distinct archive cells when `work_queue` runs dry.
    refill_lock: Mutex<()>,
    empty_warned: AtomicBool,
    stop_flag: Arc<AtomicBool>,
    pause_flag: AtomicBool,
    best_size: AtomicU64,
    best_depth: AtomicU64,
    base_size: AtomicU64,
    max_depth: AtomicU64, // u64::MAX means no cap
}

impl SharedTargetControl {
    #[allow(clippy::too_many_arguments)]
    fn switch_target(
        &self,
        new_idx: usize,
        seed: &Network,
        base_size: usize,
        max_depth: Option<usize>,
        layer_spans: &[usize],
        policy: SelfDualPolicy,
        base_seed: u64,
        max_window_k: usize,
        mode: MarathonMode,
        p5: MarathonP5Options,
    ) {
        let ep = self.epoch.fetch_add(1, Ordering::AcqRel) + 1;
        self.active_target_idx
            .store(new_idx as u64, Ordering::Release);
        self.best_size.store(seed.size() as u64, Ordering::Release);
        self.best_depth
            .store(seed.depth() as u64, Ordering::Release);
        self.base_size.store(base_size as u64, Ordering::Release);
        self.max_depth
            .store(max_depth.map_or(u64::MAX, |d| d as u64), Ordering::Release);
        *self.elite_seed.lock().unwrap_or_else(|e| e.into_inner()) = seed.clone();
        self.escape_seeds
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clear();
        self.queue.reset_with_seed(seed);

        let arc_net = Arc::new(seed.clone());
        let wins = build_marathon_windows_full(
            seed,
            layer_spans,
            policy,
            base_seed ^ ep,
            max_window_k,
            mode,
            p5,
        );
        if wins.is_empty() {
            self.empty_warned.store(true, Ordering::Release);
            let layers = seed.layers();
            let mut min_k = usize::MAX;
            let mut max_k = 0usize;
            for &span in layer_spans {
                for geom in generate_layer_windows(seed, span) {
                    let k = estimate_window_k(&layers, &geom);
                    min_k = min_k.min(k);
                    max_k = max_k.max(k);
                }
            }
            let k_range = if min_k <= max_k {
                format!("{min_k}..={max_k}")
            } else {
                "none".to_string()
            };
            eprintln!(
                "WARNING: build_marathon_windows_for_mode returned 0 windows for target N{}L{}D{} (spans={layer_spans:?}, max_window_k={max_window_k}, available window k={k_range}). Increase --max-window-k or pass 0 for unlimited.",
                seed.n,
                seed.size(),
                seed.depth()
            );
        } else {
            self.empty_warned.store(false, Ordering::Release);
        }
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
        mode: MarathonMode,
        p5: MarathonP5Options,
    ) {
        let ep = self.epoch.fetch_add(1, Ordering::AcqRel) + 1;
        let idx = self.active_target_idx.load(Ordering::Acquire) as usize;
        self.best_size
            .store(new_best.size() as u64, Ordering::Release);
        self.best_depth
            .store(new_best.depth() as u64, Ordering::Release);
        if matches!(mode, MarathonMode::CompressDepth { .. }) {
            let cur_max = self.max_depth.load(Ordering::Acquire);
            self.max_depth
                .store(cur_max.min(new_best.depth() as u64), Ordering::Release);
        }
        *self.elite_seed.lock().unwrap_or_else(|e| e.into_inner()) = new_best.clone();
        self.queue.reset_with_seed(new_best);

        let arc_net = Arc::new(new_best.clone());
        let wins = build_marathon_windows_full(
            new_best,
            layer_spans,
            policy,
            seed_mix ^ ep,
            max_window_k,
            mode,
            p5,
        );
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
        self.queue.push_neutral(net.clone());
    }

    fn next_window(
        &self,
        layer_spans: &[usize],
        policy: SelfDualPolicy,
        seed_counter: &AtomicU64,
        max_window_k: usize,
        mode: MarathonMode,
        p5: MarathonP5Options,
    ) -> Option<WindowWorkItem> {
        // Fast path: pop next window from active queue without contending on refill_lock.
        {
            let mut wq = self.work_queue.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(item) = wq.pop_front() {
                return Some(item);
            }
        }

        // Single-flight refill path: only one worker pulls a cell from MapElitesArchive and
        // populates work_queue, ensuring exact single-flight `basins_consumed` accounting.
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
            .pop_next_basin()
            .unwrap_or_else(|| self.elite_seed.lock().unwrap_or_else(|e| e.into_inner()).clone());
        let mix = seed_counter.fetch_add(0x9E37_79B9_7F4A_7C15, Ordering::Relaxed);
        let wins = build_marathon_windows_full(
            &basin_net,
            layer_spans,
            policy,
            mix,
            max_window_k,
            mode,
            p5,
        );
        if wins.is_empty() {
            if !self.empty_warned.swap(true, Ordering::AcqRel) {
                eprintln!(
                    "WARNING: 0 SAT-LNS windows match max_window_k={max_window_k} for basin N{}L{}D{} (spans={layer_spans:?}); workers will back off instead of spinning.",
                    basin_net.n,
                    basin_net.size(),
                    basin_net.depth()
                );
            }
            return None;
        }
        self.empty_warned.store(false, Ordering::Release);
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
    run_split_ccd_marathon_with_p5(cfg, &MarathonP5Options::default(), a2, telemetry)
}

/// Same as [`run_split_ccd_marathon`], accepting explicit [`MarathonP5Options`].
pub fn run_split_ccd_marathon_with_p5(
    cfg: &MarathonConfig,
    p5: &MarathonP5Options,
    a2: &A2Runtime,
    telemetry: &mut VisualisPublisher,
) -> MarathonSummary {
    run_split_ccd_marathon_controlled(cfg, p5, a2, telemetry, Mode::Off)
}

pub fn run_split_ccd_marathon_controlled(
    cfg: &MarathonConfig,
    p5: &MarathonP5Options,
    a2: &A2Runtime,
    telemetry: &mut VisualisPublisher,
    early_abort: Mode,
) -> MarathonSummary {
    let ml = Arc::new(Mutex::new(Snapshot {mode: early_abort, ..Default::default()}));
    let p5 = *p5;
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

    let mode = cfg.mode;
    let knuth_orbit = cfg.knuth_orbit;
    let mode_label = match mode {
        MarathonMode::ReduceSize => "reduce".to_string(),
        MarathonMode::CompressDepth { target_delta } => {
            if target_delta >= 0 {
                format!("depth(δ+{target_delta})")
            } else {
                format!("depth(δ{target_delta})")
            }
        }
    };
    let n19_thresholds = load_projection_thresholds(&cfg.baselines_dir, 19);

    let mut active_idx = 0usize;
    let initial_best = states[active_idx].best.clone();
    let shared = Arc::new(SharedTargetControl {
        epoch: AtomicU64::new(0),
        active_target_idx: AtomicU64::new(0),
        elite_seed: Mutex::new(initial_best.clone()),
        escape_seeds: Mutex::new(VecDeque::new()),
        queue: Arc::new(MapElitesArchive::new(initial_best.n)),
        work_queue: Mutex::new(VecDeque::new()),
        refill_lock: Mutex::new(()),
        empty_warned: AtomicBool::new(false),
        stop_flag: Arc::new(AtomicBool::new(false)),
        pause_flag: AtomicBool::new(false),
        best_size: AtomicU64::new(initial_best.size() as u64),
        best_depth: AtomicU64::new(initial_best.depth() as u64),
        base_size: AtomicU64::new(states[active_idx].target.published_size as u64),
        max_depth: AtomicU64::new(states[active_idx].target.published_depth as u64),
    });
    shared.switch_target(
        active_idx,
        &initial_best,
        states[active_idx].target.published_size,
        Some(states[active_idx].target.published_depth),
        &layer_spans,
        cfg.self_dual,
        cfg.seed,
        max_window_k,
        mode,
        p5,
    );

    println!(
        "marathon(split-ccd) START: mode={mode_label} targets=[{}] secs={} ccd_src={} ccd0={:?} ccd1={:?} total_workers={} quota={:?} win_timeout_ms={} layer_spans={:?} max_window_k={} knuth_orbit={} map_elites_cap={} escape_slack={} self_dual={} out_dir={} records_dir={} telemetry_secs={:.1}",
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
        knuth_orbit,
        shared.queue.capacity(),
        cfg.escape_slack,
        cfg.self_dual.as_str(),
        cfg.out_dir.display(),
        cfg.records_dir.display(),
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
            value: format!("split-ccd marathon ({mode_label})"),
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
            key: "map_elites_capacity".to_string(),
            value: shared.queue.capacity().to_string(),
        },
        ConfigRow {
            key: "knuth_orbit".to_string(),
            value: knuth_orbit.to_string(),
        },
        ConfigRow {
            key: "late_cones".to_string(),
            value: if p5.late_cones {
                format!("on(max={},L5+,cross<=5)", p5.late_cones_max)
            } else {
                "off".to_string()
            },
        },
        ConfigRow {
            key: "out_dir".to_string(),
            value: cfg.out_dir.display().to_string(),
        },
    ]);
    telemetry.set_scoreboard(build_scoreboard(&states));
    let t0_utc = now_utc_rfc3339();
    telemetry.record_ml(*ml.lock().unwrap());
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
        queue_depth: shared.queue.dirty_len() as i64,
        unique_cells_swept: shared.queue.unique_cells_swept() as i64,
        map_elites_cells: shared.queue.occupied_cells() as i64,
        map_elites_capacity: shared.queue.capacity() as i64,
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
            let base_sz = ev_shared.base_size.load(Ordering::Acquire) as usize;
            let md_raw = ev_shared.max_depth.load(Ordering::Acquire);
            let max_depth = (md_raw != u64::MAX).then_some(md_raw as usize);
            let archive_size_cap = match mode {
                MarathonMode::ReduceSize => best_sz,
                MarathonMode::CompressDepth { target_delta } => {
                    ((base_sz as isize) + target_delta).max(0) as usize
                }
            };
            let elite = ev_shared.elite_seed.lock().unwrap_or_else(|e| e.into_inner()).clone();

            // Decide burst mode BEFORE popping escape_seeds so ruin pops 1 seed instead of discarding 2.
            let queue_high =
                ev_shared.queue.dirty_len() * 4 >= ev_shared.queue.capacity() * 3;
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
                let is_better = match mode {
                    MarathonMode::ReduceSize => {
                        depth_ok && (cs < best_sz || (cs == best_sz && cd < best_dp))
                    }
                    MarathonMode::CompressDepth { target_delta } => {
                        let cap = ((base_sz as isize) + target_delta).max(0) as usize;
                        cs <= cap && (cd < best_dp || (cd == best_dp && cs < best_sz))
                    }
                };
                if is_better {
                    let mut slot = cand_sink.lock().unwrap_or_else(|e| e.into_inner());
                    let replace = match slot.as_ref() {
                        None => true,
                        Some(prev) => match mode {
                            MarathonMode::ReduceSize => is_strict_improvement(&cand, prev),
                            MarathonMode::CompressDepth { .. } => {
                                cd < prev.depth()
                                    || (cd == prev.depth() && cs < prev.size())
                            }
                        },
                    };
                    if replace {
                        *slot = Some(cand.clone());
                    }
                }
                if depth_ok && cs <= archive_size_cap && queue_sink.push_distinct(cand) {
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
                let better = match mode {
                    MarathonMode::ReduceSize => {
                        depth_ok && (b.size() < best_sz || (b.size() == best_sz && b.depth() < best_dp))
                    }
                    MarathonMode::CompressDepth { target_delta } => {
                        let cap = ((base_sz as isize) + target_delta).max(0) as usize;
                        b.size() <= cap
                            && (b.depth() < best_dp || (b.depth() == best_dp && b.size() < best_sz))
                    }
                };
                if better {
                    let replace = best_cand.as_ref().is_none_or(|prev| match mode {
                        MarathonMode::ReduceSize => is_strict_improvement(b, prev),
                        MarathonMode::CompressDepth { .. } => {
                            b.depth() < prev.depth()
                                || (b.depth() == prev.depth() && b.size() < prev.size())
                        }
                    });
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
        let stats = Arc::clone(&ml);
        ccd0_handles.push(thread::spawn(move || {
            let mut retries = RetryQueue::default();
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
                let urgent = remaining_ms <= w_timeout_ms.saturating_mul(2).saturating_add(1000);
                let (item, retry) = if let Some(item) = retries.take_due(urgent) {
                    (item, true)
                } else if let Some(item) = w_shared.next_window(
                    &w_spans, w_policy, &w_seed_ctr, max_window_k, mode, p5,
                ) {
                    (item, false)
                } else {
                    if retries.is_empty() {
                        thread::sleep(Duration::from_millis(250));
                    }
                    continue;
                };
                if item.epoch != w_shared.epoch.load(Ordering::Acquire) {
                    if retry { stats.lock().unwrap().expired += 1; }
                    continue;
                }
                let eff_timeout = w_timeout_ms.min(remaining_ms.max(250));
                let md_raw = w_shared.max_depth.load(Ordering::Acquire);
                let max_depth = (md_raw != u64::MAX).then_some(md_raw as usize);
                let base_sz = w_shared.base_size.load(Ordering::Acquire) as usize;

                let (lns_mode, use_warm_neutral) = match mode {
                    MarathonMode::ReduceSize => (LnsMode::ReduceSize { target_drop: 1 }, true),
                    MarathonMode::CompressDepth { target_delta } => {
                        let max_total = ((base_sz as isize) + target_delta).max(0) as usize;
                        let win_delta = (max_total as isize) - (item.basin.size() as isize);
                        let span = match item.window.geom {
                            WindowGeometry::LayerSlice { num_layers, .. } => num_layers,
                            WindowGeometry::WireSubset {
                                start_layer,
                                end_layer,
                                ..
                            } => end_layer.saturating_sub(start_layer),
                            WindowGeometry::ComparatorSlice { .. } => 4,
                        };
                        (
                            LnsMode::CompressDepth {
                                max_layers: span.saturating_sub(1).max(1),
                                target_delta: win_delta,
                            },
                            false,
                        )
                    }
                };

                // Enable external Knuth TAOCP 5.3.4 Ex. 16 `{S_π}` multiplier on non-tail windows.
                let has_suffix = match item.window.geom {
                    WindowGeometry::LayerSlice {
                        start_layer,
                        num_layers,
                    } => start_layer.saturating_add(num_layers) < item.basin.depth(),
                    WindowGeometry::WireSubset { end_layer, .. } => {
                        end_layer < item.basin.depth()
                    }
                    WindowGeometry::ComparatorSlice { start, len } => {
                        start.saturating_add(len) < item.basin.size()
                    }
                };
                let eff_knuth_orbit = if has_suffix { knuth_orbit } else { 0 };

                let (initial_seeds, batch_size) = match item.window.geom {
                    WindowGeometry::LayerSlice { num_layers: 3 | 4, .. } => (0, 0),
                    _ => (24, 12),
                };
                let wcfg = LnsConfig {
                    mode: lns_mode,
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: max_depth,
                    initial_seeds,
                    batch_size,
                    round_timeout_ms: eff_timeout,
                    portfolio_threads: 1,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: eff_timeout,
                    window_timeout_ms: eff_timeout,
                    seed: item.window.seed,
                    solver_profile_id: tid,
                    adaptive_cutoff: true,
                    warm_neutral_after_unsat_ms: use_warm_neutral.then_some(300),
                    warm_neutral_budget_ms: 300,
                    knuth_orbit_budget: eff_knuth_orbit,
                    ..Default::default()
                };
                // Never recursively defer a retry. Reserve time for a complete
                // replay and keep at most one outstanding item per worker.
                let policy = if retry || !retries.is_empty() || (urgent && early_abort == Mode::Active) {
                    Mode::Off
                } else {
                    early_abort
                };
                let (result, decision) = optimize_window_controlled(
                    &item.basin,
                    &item.window.geom,
                    &wcfg,
                    item.window.extra_layers,
                    item.window.self_dual,
                    &mut selector,
                    policy,
                    adaptive::THRESHOLD,
                );
                if decision.score.is_some() {
                    stats.lock().unwrap().record(decision, result.as_ref().map(|r| r.status));
                }
                let Some(res) = result else {
                    retries.defer(item);
                    continue;
                };
                if retry {
                    stats.lock().unwrap().retry(res.status);
                }

                // A fresh neutral solve uses the current depth, not the compressed depth.
                let mut neutral_followup = None;
                if matches!(mode, MarathonMode::CompressDepth { .. })
                    && res.status == LnsStatus::Unsat
                    && item.epoch == w_shared.epoch.load(Ordering::Acquire)
                    && let Some(n_budget) = neutral_budget_ms(
                        &item.window,
                        item.basin.depth(),
                        res.telemetry.total_solve_ms,
                        deadline.saturating_duration_since(Instant::now()).as_millis() as u64,
                    )
                {
                    if let WindowGeometry::LayerSlice {
                        start_layer,
                        num_layers,
                    } = item.window.geom
                    {
                        let sub_geom = WindowGeometry::LayerSlice {
                            start_layer,
                            num_layers: num_layers.saturating_sub(1).max(2),
                        };
                        let ncfg = LnsConfig {
                            mode: LnsMode::NeutralJump,
                            encoding: WindowEncoding::Layer,
                            max_depth_limit: Some(item.basin.depth()),
                            initial_seeds: 16,
                            batch_size: 8,
                            round_timeout_ms: n_budget,
                            portfolio_threads: 1,
                            portfolio_pin: PinMode::Off,
                            portfolio_timeout_ms: n_budget,
                            window_timeout_ms: n_budget,
                            seed: item.window.seed ^ 0x4E45_5554_5241_4C01,
                            solver_profile_id: tid,
                            adaptive_cutoff: true,
                            ..Default::default()
                        };
                        let nres = optimize_window_with_selector(
                            &item.basin,
                            &sub_geom,
                            &ncfg,
                            0,
                            item.window.self_dual,
                            &mut selector,
                        );
                        if nres.status == LnsStatus::Neutral {
                            neutral_followup = nres.network;
                        }
                    }
                }

                let _ = w_tx.send(WindowCompletion {
                    epoch: item.epoch,
                    target_idx: item.target_idx,
                    window_k: res.window_k,
                    solve_ms: res.telemetry.total_solve_ms,
                    clauses: res.telemetry.clauses,
                    cegar_rounds: res.telemetry.cegar_rounds,
                    status: res.status,
                    self_dual: item.window.self_dual,
                    is_cone: matches!(item.window.geom, WindowGeometry::WireSubset { .. }),
                    knuth_attempts: res.knuth_orbit_attempted,
                    knuth_hit: res.knuth_orbit_hit,
                    neutral_followup,
                    candidate: res.network,
                });
            }
            if !retries.is_empty() {
                stats.lock().unwrap().expired += 1;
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
    let mut total_knuth_attempts = 0u64;
    let mut total_knuth_hits = 0u64;
    let mut projection_hits = 0u64;
    let mut projected_n20_sigs: HashSet<u64> = HashSet::new();
    let mut last_neutral_proj_check = Instant::now() - Duration::from_secs(60);
    let mut total_evolver_moves = 0u64;
    let mut records_found = 0u64;
    let mut stopped_by_a2 = false;

    let maybe_watch_n20_projection = |cand: &Network,
                                      is_new_best: bool,
                                      target_id: &str,
                                      elapsed: f64,
                                      projected_sigs: &mut HashSet<u64>,
                                      last_neutral_check: &mut Instant,
                                      projection_hits: &mut u64,
                                      telemetry: &mut VisualisPublisher| {
        if !should_run_n20_projection_watch(cand, is_new_best) {
            return;
        }
        // Rate-limit non-new-best neutral-jump scans (e.g. 91@d12) so the coordinator never
        // stalls, while always scanning new bests, size<=90, and size<=92@d<=11 immediately.
        let urgent = is_new_best || cand.size() <= 90 || (cand.size() <= 92 && cand.depth() <= 11);
        if !urgent && last_neutral_check.elapsed() < Duration::from_secs(10) {
            return;
        }
        let sig = basin_signature(cand);
        if projected_sigs.len() >= 10_000 || !projected_sigs.insert(sig) {
            return;
        }
        if !urgent {
            *last_neutral_check = Instant::now();
        }
        let hits = check_single_wire_projections(
            cand,
            &n19_thresholds,
            Some(&cfg.records_dir),
            target_id,
            elapsed,
        );
        for h in hits {
            *projection_hits += 1;
            println!(
                "*** N20->N19 PROJECTION RECORD *** source={target_id} wire={} fix={} -> N19L{}D{} (vs L{}D{}) swar={:.2}ms scalar={:.2}ms saved={:?}",
                h.wire,
                u8::from(h.fixed_one),
                h.network.size(),
                h.network.depth(),
                h.baseline_size,
                h.baseline_depth,
                h.report.swar_ms,
                h.report.scalar_ms,
                h.checkpoint_paths.as_ref().map(|p| p.0.display().to_string())
            );
            telemetry.record_event(EventRow {
                time: now_utc_rfc3339(),
                event: "PROJECTION_RECORD".to_string(),
                detail: format!(
                    "N20->N19 wire={} fix={} -> N19L{}D{} (baseline L{}D{}, double_verify PASS)",
                    h.wire,
                    u8::from(h.fixed_one),
                    h.network.size(),
                    h.network.depth(),
                    h.baseline_size,
                    h.baseline_depth
                ),
            });
        }
    };

    let handle_candidate_record = |cand: Network,
                                   t_idx: usize,
                                   active_idx: usize,
                                   origin: &str,
                                   states: &mut [TargetState],
                                   telemetry: &mut VisualisPublisher,
                                   shared: &Arc<SharedTargetControl>,
                                   records_found: &mut u64,
                                   projected_sigs: &mut HashSet<u64>,
                                   last_neutral_check: &mut Instant,
                                   projection_hits: &mut u64|
     -> bool {
        if t_idx >= states.len() {
            return false;
        }
        let base_sz = states[t_idx].target.published_size;
        let cur_best = &states[t_idx].best;
        if !is_marathon_improvement(&cand, cur_best, mode, base_sz) {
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
        let _ = write_marathon_checkpoint(
            &cfg.records_dir,
            &states[t_idx].target,
            &cand,
            &report,
            elapsed,
            true,
        );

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
        maybe_watch_n20_projection(
            &cand,
            true,
            &states[t_idx].target.id,
            elapsed,
            projected_sigs,
            last_neutral_check,
            projection_hits,
            telemetry,
        );
        if t_idx == active_idx {
            shared.update_elite(
                &cand,
                &layer_spans,
                cfg.self_dual,
                cfg.seed ^ *records_found,
                max_window_k,
                mode,
                p5,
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
                    &mut projected_n20_sigs,
                    &mut last_neutral_proj_check,
                    &mut projection_hits,
                );
            }
        }

        for w in drained_wins {
            if w.target_idx < states.len() {
                states[w.target_idx].windows += 1;
            }
            total_windows += 1;
            total_knuth_attempts += w.knuth_attempts as u64;
            if w.knuth_hit {
                total_knuth_hits += 1;
            }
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
                    let origin = if w.knuth_hit {
                        "CCD0-SAT-LNS-Knuth"
                    } else {
                        "CCD0-SAT-LNS"
                    };
                    if let Some(cand) = w.candidate {
                        let _ = handle_candidate_record(
                            cand,
                            w.target_idx,
                            active_idx,
                            origin,
                            &mut states,
                            telemetry,
                            &shared,
                            &mut records_found,
                            &mut projected_n20_sigs,
                            &mut last_neutral_proj_check,
                            &mut projection_hits,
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
                            maybe_watch_n20_projection(
                                &cand,
                                false,
                                &states[w.target_idx.min(states.len() - 1)].target.id,
                                t_start.elapsed().as_secs_f64(),
                                &mut projected_n20_sigs,
                                &mut last_neutral_proj_check,
                                &mut projection_hits,
                                telemetry,
                            );
                            telemetry.record_event(EventRow {
                                time: now_utc_rfc3339(),
                                event: "NEUTRAL_JUMP".to_string(),
                                detail: format!(
                                    "{} neutral jump N{}L{}D{} (sd={}) double-verified & fed to MAP-Elites",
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
            if let Some(ncand) = w.neutral_followup {
                let rep = verify_record_double(&ncand);
                if rep.valid && w.epoch == shared.epoch.load(Ordering::Acquire) {
                    if w.target_idx < states.len() {
                        states[w.target_idx].neutral += 1;
                    }
                    total_neutral += 1;
                    shared.feed_neutral_seed(&ncand);
                    maybe_watch_n20_projection(
                        &ncand,
                        false,
                        &states[w.target_idx.min(states.len() - 1)].target.id,
                        t_start.elapsed().as_secs_f64(),
                        &mut projected_n20_sigs,
                        &mut last_neutral_proj_check,
                        &mut projection_hits,
                        telemetry,
                    );
                }
            }
            telemetry.record_marathon_window(MarathonWindowSample {
                time: now_utc_rfc3339(),
                target: states[w.target_idx.min(states.len() - 1)].target.id.clone(),
                window_k: w.window_k as i64,
                solve_ms: w.solve_ms,
                clauses: w.clauses as i64,
                cegar_rounds: w.cegar_rounds as i64,
                status: format!("{:?}", w.status).to_ascii_uppercase(),
                self_dual: if w.is_cone {
                    "cone".to_string()
                } else if w.self_dual {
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
                states[active_idx].target.published_size,
                max_d,
                &layer_spans,
                cfg.self_dual,
                cfg.seed.wrapping_add(total_windows),
                max_window_k,
                mode,
                p5,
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
            telemetry.record_ml(*ml.lock().unwrap());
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
                queue_depth: shared.queue.dirty_len() as i64,
                unique_cells_swept: shared.queue.unique_cells_swept() as i64,
                map_elites_cells: shared.queue.occupied_cells() as i64,
                map_elites_capacity: shared.queue.capacity() as i64,
            });
            telemetry.set_scoreboard(build_scoreboard(&states));
            try_flush_telemetry(telemetry, false, Some(MeasurementStatus::Running));
        }

        if last_console.elapsed() >= Duration::from_secs(5) {
            let elapsed = t_start.elapsed().as_secs_f64();
            let st = &states[active_idx];
            println!(
                "[{:6.1}s] target={} best=L{}D{} (d={:+}) fed={} swept={} unique_cells_swept={} cells={}/{} ccd1={:.3}Mst/s sat_win={} unsat={} ({:.1}/m) neut={} orb={}/{} to={} rec={}",
                elapsed,
                st.target.id,
                st.best.size(),
                st.best.depth(),
                st.best.size() as isize - st.target.published_size as isize,
                shared.queue.unique_fed(),
                shared.queue.basins_consumed(),
                shared.queue.unique_cells_swept(),
                shared.queue.occupied_cells(),
                shared.queue.capacity(),
                rolling_msteps_per_s,
                total_windows,
                total_unsat,
                if elapsed > 0.1 {
                    (total_unsat as f64 * 60.0) / elapsed
                } else {
                    0.0
                },
                total_neutral,
                total_knuth_attempts,
                total_knuth_hits,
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
                &mut projected_n20_sigs,
                &mut last_neutral_proj_check,
                &mut projection_hits,
            );
        }
    }
    while let Ok(w) = win_rx.try_recv() {
        if w.target_idx < states.len() {
            states[w.target_idx].windows += 1;
        }
        total_windows += 1;
        total_knuth_attempts += w.knuth_attempts as u64;
        if w.knuth_hit {
            total_knuth_hits += 1;
        }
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
                let origin = if w.knuth_hit {
                    "CCD0-SAT-LNS-Knuth"
                } else {
                    "CCD0-SAT-LNS"
                };
                if let Some(cand) = w.candidate {
                    let _ = handle_candidate_record(
                        cand,
                        w.target_idx,
                        active_idx,
                        origin,
                        &mut states,
                        telemetry,
                        &shared,
                        &mut records_found,
                        &mut projected_n20_sigs,
                        &mut last_neutral_proj_check,
                        &mut projection_hits,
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
        if let Some(ncand) = w.neutral_followup {
            if verify_record_double(&ncand).valid {
                if w.target_idx < states.len() {
                    states[w.target_idx].neutral += 1;
                }
                total_neutral += 1;
            }
        }
        telemetry.record_marathon_window(MarathonWindowSample {
            time: now_utc_rfc3339(),
            target: states[w.target_idx.min(states.len() - 1)].target.id.clone(),
            window_k: w.window_k as i64,
            solve_ms: w.solve_ms,
            clauses: w.clauses as i64,
            cegar_rounds: w.cegar_rounds as i64,
            status: format!("{:?}", w.status).to_ascii_uppercase(),
            self_dual: if w.is_cone {
                "cone".to_string()
            } else if w.self_dual {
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
    telemetry.record_ml(*ml.lock().unwrap());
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
        queue_depth: shared.queue.dirty_len() as i64,
        unique_cells_swept: shared.queue.unique_cells_swept() as i64,
        map_elites_cells: shared.queue.occupied_cells() as i64,
        map_elites_capacity: shared.queue.capacity() as i64,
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
            "elapsed={elapsed_s:.1}s mode={mode_label} windows={total_windows} unsat={total_unsat} ({unsat_per_min:.1}/min) timeouts={total_timeouts} neutral={total_neutral} knuth={total_knuth_attempts}/{total_knuth_hits} cells={}/{} fed={} swept={} unique_cells_swept={} proj_hits={projection_hits} evolver_moves={total_evolver_moves} records={records_found}",
            shared.queue.occupied_cells(),
            shared.queue.capacity(),
            shared.queue.unique_fed(),
            shared.queue.basins_consumed(),
            shared.queue.unique_cells_swept(),
        ),
    });
    if early_abort != Mode::Off {
        println!("early-abort Ridge threshold={} cap_ms={} {:?}", adaptive::THRESHOLD,
            adaptive::CAP_MS, *ml.lock().unwrap());
    }
    try_flush_telemetry(telemetry, true, Some(term_status));

    println!(
        "marathon(split-ccd) DONE: mode={mode_label} elapsed={elapsed_s:.2}s windows={total_windows} unsat={total_unsat} ({unsat_per_min:.1}/m) timeouts={total_timeouts} improved={total_improved} neutral={total_neutral} knuth_attempts={total_knuth_attempts} knuth_hits={total_knuth_hits} basins_fed={} basins_swept={} unique_cells_swept={} map_elites_cells={}/{} early_prefixes={} proj_hits={projection_hits} evolver_moves={total_evolver_moves} ({:.3}Mst/s) records={records_found} stopped_by_a2={stopped_by_a2}",
        shared.queue.unique_fed(),
        shared.queue.basins_consumed(),
        shared.queue.unique_cells_swept(),
        shared.queue.occupied_cells(),
        shared.queue.capacity(),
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
        total_knuth_attempts,
        total_knuth_hits,
        unique_basins_fed: shared.queue.unique_fed(),
        basins_swept: shared.queue.basins_consumed(),
        unique_cells_swept: shared.queue.unique_cells_swept(),
        map_elites_cells: shared.queue.occupied_cells(),
        map_elites_capacity: shared.queue.capacity(),
        projection_hits,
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
    fn repeated_fetches_do_not_inflate_archive_coverage() {
        let net = builtin_network(6).unwrap();
        let archive = MapElitesArchive::new(6);
        archive.reset_with_seed(&net);
        for _ in 0..5 {
            archive.pop_next_basin().unwrap();
        }
        assert_eq!(archive.basins_consumed(), 5);
        assert_eq!(archive.unique_cells_swept(), 1);
        archive.reset_with_seed(&net);
        assert_eq!(archive.unique_cells_swept(), 0);
        assert_eq!(archive.basins_consumed(), 5);
    }

    #[test]
    fn mid_late_neutral_probe_survives_slow_orbits_and_respects_deadline() {
        let mut window = ScheduledWindow {
            geom: WindowGeometry::LayerSlice { start_layer: 6, num_layers: 4 },
            self_dual: true,
            extra_layers: 0,
            priority: 0,
            seed: 1,
        };
        assert_eq!(neutral_budget_ms(&window, 12, 800.0, 5000), Some(1200));
        assert_eq!(neutral_budget_ms(&window, 12, 800.0, 550), Some(500));
        assert_eq!(neutral_budget_ms(&window, 12, 800.0, 200), None);
        assert_eq!(neutral_budget_ms(&window, 11, 800.0, 5000), None);
        window.self_dual = false;
        assert_eq!(neutral_budget_ms(&window, 12, 800.0, 5000), None);
        assert_eq!(neutral_budget_ms(&window, 12, 200.0, 5000), Some(280));
    }

    #[test]
    fn test_basin_queue_dedup_and_bounded_eviction() {
        let n6 = builtin_network(6).unwrap();
        let q = MapElitesArchive::new(6);
        assert_eq!(q.capacity(), 96);
        assert!(q.push_distinct(n6.clone()));
        assert!(!q.push_distinct(n6.clone()), "duplicate must be rejected");
        assert!(!q.push_distinct(n6.dual()), "dual duplicate must be rejected");
        assert_eq!(q.unique_fed(), 1);
        assert_eq!(q.occupied_cells(), 1);

        // Add distinct larger valid networks and verify bounded grid capacity.
        for i in 0..4usize {
            let mut m = n6.clone();
            m.comparators.push(Comparator::new(0, (1 + (i % 5)) as u8));
            m.comparators.push(Comparator::new((i % 4) as u8, 5));
            let _ = q.push_distinct(m);
        }
        assert!(q.occupied_cells() <= 96, "archive must stay bounded at capacity=96");
        assert!(q.pop_next_basin().is_some());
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
        let dir = std::env::temp_dir().join(format!("filum_mar_ckpt_{}", std::process::id()));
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

        // Archive deduplicates asymmetric network with its dual.
        let q = MapElitesArchive::new(5);
        assert_eq!(q.capacity(), 144);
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
        let queue = Arc::new(MapElitesArchive::new(6));
        // Push 2 networks guaranteed to occupy distinct MAP-Elites cells (self-dual vs asymmetric).
        assert!(queue.push_distinct(n6.clone()));
        let mut m_asym = n6.clone();
        m_asym.comparators.push(Comparator::new(0, 1));
        assert!(!m_asym.is_self_dual());
        assert!(queue.push_distinct(m_asym));
        assert_eq!(queue.occupied_cells(), 2);
        // A second non-improving asymmetric variant mapping to the same unswept cell is rejected
        // (keeping the cell elite untouched while tracking it in dedup).
        for i in 1..4usize {
            let mut m = n6.clone();
            m.comparators.push(Comparator::new(0, (1 + i) as u8));
            let _ = queue.push_distinct(m);
        }

        let shared = Arc::new(SharedTargetControl {
            epoch: AtomicU64::new(1),
            active_target_idx: AtomicU64::new(0),
            elite_seed: Mutex::new(n6.clone()),
            escape_seeds: Mutex::new(VecDeque::new()),
            queue: Arc::clone(&queue),
            work_queue: Mutex::new(VecDeque::new()),
            refill_lock: Mutex::new(()),
            empty_warned: AtomicBool::new(false),
            stop_flag: Arc::new(AtomicBool::new(false)),
            pause_flag: AtomicBool::new(false),
            best_size: AtomicU64::new(n6.size() as u64),
            best_depth: AtomicU64::new(n6.depth() as u64),
            base_size: AtomicU64::new(n6.size() as u64),
            max_depth: AtomicU64::new(n6.depth() as u64),
        });

        // Hammer next_window concurrently from 8 threads when work_queue starts empty:
        // single-flight refill must consume at most 2 cells (never 8!).
        let seed_ctr = Arc::new(AtomicU64::new(1));
        let barrier = Arc::new(std::sync::Barrier::new(8));
        let mut handles = Vec::new();
        for _ in 0..8 {
            let s = Arc::clone(&shared);
            let sc = Arc::clone(&seed_ctr);
            let b = Arc::clone(&barrier);
            handles.push(thread::spawn(move || {
                b.wait();
                s.next_window(
                    &[3],
                    SelfDualPolicy::Auto,
                    &sc,
                    0,
                    MarathonMode::ReduceSize,
                    MarathonP5Options::default(),
                )
            }));
        }
        let popped: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(popped.iter().all(|w| w.is_some()));
        let consumed = queue.basins_consumed();
        assert!(
            consumed <= 2,
            "single-flight refill must not discard basins under contention (consumed={consumed})"
        );
    }
}
