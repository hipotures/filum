//! Exact Window SAT-LNS (Destroy-and-Repair) synthesis engine powered by `nodus`.
//!
//! Given a valid sorting network `P o M o S`, removes middle window `M` (size `k`)
//! and synthesizes a replacement `M'` of size `k - target_drop` (or same size `k`
//! with a blocking clause for neutral jumps, or strictly fewer layers).
//!
//! Key optimizations:
//! - Exact surviving output set `O(P)` computed via `core`'s bit-sliced `OutputBitset`.
//! - **Exact suffix-equivalence feasibility**: `M'(x)` only needs `S(M'(x))` to be sorted,
//!   NOT `M'(x) == M(x)`. Suffix `S` is chained unconditionally with full constant folding.
//! - Three window geometries:
//!   1. `ComparatorSlice`: contiguous comparator slice `[start..start+len]`.
//!   2. `LayerSlice`: contiguous parallel ASAP layer slice `[start_layer..start_layer+num_layers]`.
//!   3. `WireSubset`: localized active-wire subset `m <= 12` across `[start_layer..end_layer]`
//!      with exact chained fixed crossing gates!
//! - Both `Slot` encoding (exact comparator count + disjoint-commutation symmetry breaking)
//!   and `Layer` encoding (ASAP-push + Sinz size cap + parallel depth control).
//! - Hybrid CEGAR via `nodus`: 1T incremental Solver -> multi-thread `PortfolioSolver` escalation.

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use nodus::sat_parallel::diversify_config;
use nodus::{Lit, PinMode, SolveBudget, SolveStatus, SolverConfig};

use crate::cegar_select::CegarSelector;
use crate::network::{
    Comparator, MAX_BITSET_N, Network, compute_depth, compute_layers, enumerate_suffix_orbit,
    is_sorted_bits,
};
use crate::sat_common::{
    CnfBuilder, MonotonePolarity, SatTelemetry, Signal, dual_vector, encode_at_least_k_totalizer,
    encode_at_most_k_sinz, encode_comparator_fixed_signal, encode_comparator_fixed_signal_monotone,
    encode_comparator_guarded_signal, encode_comparator_guarded_signal_monotone,
    encode_exactly_one, encode_fixed_suffix_and_assert_sorted,
    encode_fixed_suffix_and_assert_sorted_monotone, encode_passthrough_guarded_signal,
    encode_passthrough_guarded_signal_monotone, is_slice_self_dual, mirror_comparator,
    propagate_fixed_u32, select_diverse_vectors,
};
use crate::topology::{CpuTopology, SchedMode, ScopedAffinity, pin_current_thread_to_cpu};
use crate::verifier::{
    collect_failing_inputs_diverse, verify_exhaustive_scalar, verify_exhaustive_swar_comparators,
};

/// Geometry of the extracted window `M` inside `P o M o S`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WindowGeometry {
    /// Contiguous slice of comparators `[start..start+len]` in chronological order.
    ComparatorSlice { start: usize, len: usize },
    /// Contiguous slice of ASAP parallel layers `[start_layer..start_layer+num_layers]`.
    LayerSlice {
        start_layer: usize,
        num_layers: usize,
    },
    /// Localized subset of active wires (`m <= 12`) inside `[start_layer..end_layer]`.
    /// Any crossing gate touching one wire inside `wires` and one outside is modeled
    /// as an exact fixed gate between mutable segments.
    WireSubset {
        start_layer: usize,
        end_layer: usize,
        wires: Vec<u8>,
    },
}

/// Optimization objective for replacing window `M` (size `k`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LnsMode {
    /// Synthesize a strictly smaller replacement `M'` of size `<= k - target_drop`.
    ReduceSize { target_drop: usize },
    /// Synthesize a structurally distinct valid replacement `M'` of size `<= k`.
    NeutralJump,
    /// Synthesize a valid replacement `M'` of size `<= k` using at most `max_layers` parallel layers.
    ReduceDepth { max_layers: usize },
    /// Reverse-direction depth compression: synthesize a valid replacement `M'` using at most
    /// `max_layers` parallel layers with comparator budget `<= k + target_delta` (e.g. `4L -> 3L`
    /// with `target_delta = 0` or `+1` to turn `N20L91D12` into `N20L92D11`).
    CompressDepth {
        max_layers: usize,
        target_delta: isize,
    },
}

/// SAT encoding style for the middle window `M'`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowEncoding {
    /// Automatically choose `Slot` for comparator-slice/wire-subset size reduction,
    /// and `Layer` for layer-slice / depth reduction.
    Auto,
    /// Sequential comparator slots (exact count `K`, disjoint-commutation canonical order).
    Slot,
    /// Parallel ASAP layers (ASAP-push + Sinz size cap).
    Layer,
}

/// Symmetry constraint mode for Layer-form SAT-LNS windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SymmetryMode {
    /// No reflection-symmetry constraint (full asymmetric search).
    #[default]
    None,
    /// Strict even-`N` layer-by-layer self-duality (halves orbit variables; skips redundant
    /// `dual(v)` vectors when the fixed tail is also self-dual; forces odd-`N` middle wire idle).
    StrictSelfDual,
    /// Partial / staggered reflection symmetry (ideal for odd `N`): unlocks the middle wire
    /// `m = (n-1)/2`, keeps `g(l, c)` and `g(l, mirror(c))` distinct (so `dual(v)` is NEVER
    /// skipped!), and constrains the non-mid non-self-mirror defect count `sum(d) <= sym_defect`.
    /// When `lag1` is `true`, uses staggered `lag <= 1` reflection matching (`[l-1..=l+1]`).
    NearSelfDual { sym_defect: usize, lag1: bool },
}

/// Computes the exact non-middle, non-self-mirror reflection defect of `layers` on `n` wires
/// under the wire-reversal involution `i <-> n - 1 - i`.
///
/// - When `lag1 == false`: counts unordered non-mid non-self-mirror orbits `{c, mirror(c)}`
///   in each layer where exactly one of `{c, mirror(c)}` is present.
/// - When `lag1 == true`: counts non-mid non-self-mirror comparators `(l, c)` whose mirror
///   does not appear in any layer `l' in [l-1 ..= l+1]` within `layers`.
///
/// Note: for odd `n`, comparators touching the middle wire `m = n / 2` are excluded so
/// unlocking `m` incurs zero defect penalty.
pub fn window_mirror_defect(n: usize, layers: &[Vec<Comparator>], lag1: bool) -> usize {
    let mid = n / 2;
    let is_odd = (n & 1) == 1;
    let touches_mid = |c: Comparator| is_odd && (c.i as usize == mid || c.j as usize == mid);

    if !lag1 {
        let mut defect = 0usize;
        for layer in layers {
            let lset: HashSet<Comparator> = layer.iter().copied().collect();
            let mut seen_orb: HashSet<Comparator> = HashSet::new();
            for &c in layer {
                let mc = mirror_comparator(n, c);
                if c == mc || touches_mid(c) {
                    continue;
                }
                let canon = if (mc.i, mc.j) < (c.i, c.j) { mc } else { c };
                if !seen_orb.insert(canon) {
                    continue;
                }
                if lset.contains(&c) != lset.contains(&mc) {
                    defect += 1;
                }
            }
        }
        defect
    } else {
        let sets: Vec<HashSet<Comparator>> = layers
            .iter()
            .map(|l| l.iter().copied().collect())
            .collect();
        let mut defect = 0usize;
        for (li, layer) in layers.iter().enumerate() {
            let lo = li.saturating_sub(1);
            let hi = (li + 1).min(layers.len().saturating_sub(1));
            for &c in layer {
                let mc = mirror_comparator(n, c);
                if c == mc || touches_mid(c) {
                    continue;
                }
                let matched = sets[lo..=hi].iter().any(|s| s.contains(&mc));
                if !matched {
                    defect += 1;
                }
            }
        }
        defect
    }
}

/// Configuration for [`optimize_window`].
#[derive(Clone, Debug)]
pub struct LnsConfig {
    pub mode: LnsMode,
    pub encoding: WindowEncoding,
    /// Optional global depth limit on the reconstructed full network `P o M' o S`.
    pub max_depth_limit: Option<usize>,
    /// Number of extra idle/neighbor wires (outside `M`'s touched wires) to allow in `M'`.
    pub allow_extra_wires: usize,
    /// Initial curated failing seed vectors drawn from `O(P)` where `P o S` fails.
    pub initial_seeds: usize,
    /// Maximum diverse counterexamples injected per CEGAR round.
    pub batch_size: usize,
    pub max_cegar_rounds: usize,
    /// Per-round 1T incremental timeout before escalating to `PortfolioSolver`.
    pub round_timeout_ms: u64,
    pub portfolio_threads: usize,
    pub portfolio_pin: PinMode,
    pub portfolio_timeout_ms: u64,
    pub window_timeout_ms: u64,
    pub use_sym_break: bool,
    pub seed: u64,
    /// Worker profile index passed to `nodus::sat_parallel::diversify_config` (`0` = default 1T profile).
    pub solver_profile_id: usize,
    /// Optional per-round conflict budget passed to `SolveBudget::max_conflicts`.
    pub max_round_conflicts: Option<u64>,
    /// Enable two-tier adaptive cutoff to abort thrashing high-round early windows quickly.
    pub adaptive_cutoff: bool,
    /// Enable sound layer-1 dead-on-entry propagation (`(!has_l0_max[a] && !has_l0_min[b]) => !g1(a,b)`).
    pub use_l1_dead_prop: bool,
    /// Use exact one-sided monotone gate encoding (`3` clauses/comparator vs `6`).
    pub use_monotone_encoding: bool,
    /// When `Some(gate_ms)` in pure 1T Layer `ReduceSize { target_drop: 1 }` mode, if Phase A
    /// proves `<= k-1` UNSAT within `gate_ms` due to the cardinality assumption, flip one
    /// assumption to `<= k` + 1 short blocking clause inside the same warm solver to seek a neutral jump.
    pub warm_neutral_after_unsat_ms: Option<u64>,
    /// Budget (ms) for the warm Phase-B neutral jump after a fast Phase-A UNSAT.
    pub warm_neutral_budget_ms: u64,
    /// Maximum number of external Knuth TAOCP 5.3.4 Ex. 16 suffix permutation orbit variants
    /// `{S_π}` (`π' == id`, zero depth increase) to solve after the base suffix proves `UNSAT`
    /// (`0` disables outer orbit expansion).
    pub knuth_orbit_budget: usize,
}

impl Default for LnsConfig {
    fn default() -> Self {
        Self {
            mode: LnsMode::ReduceSize { target_drop: 1 },
            encoding: WindowEncoding::Auto,
            max_depth_limit: None,
            allow_extra_wires: 0,
            initial_seeds: 48,
            batch_size: 24,
            max_cegar_rounds: 40,
            round_timeout_ms: 8_000,
            portfolio_threads: 16,
            portfolio_pin: PinMode::Off,
            portfolio_timeout_ms: 60_000,
            window_timeout_ms: 120_000,
            use_sym_break: true,
            seed: 0x5A71_1450_BEEF_CAFE,
            solver_profile_id: 0,
            max_round_conflicts: None,
            adaptive_cutoff: false,
            use_l1_dead_prop: true,
            use_monotone_encoding: true,
            warm_neutral_after_unsat_ms: None,
            warm_neutral_budget_ms: 300,
            knuth_orbit_budget: 0,
        }
    }
}

/// Outcome status of a single SAT-LNS window optimization attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LnsStatus {
    /// Found a strictly improved (smaller or shallower) exhaustively verified network.
    Improved,
    /// Found a distinct valid neutral-jump network at the same size.
    Neutral,
    /// Proved no valid replacement exists within this window/mode/encoding.
    Unsat,
    /// Exceeded time or CEGAR round limit.
    Timeout,
    /// Window invalid, empty, or already trivial (skipped without SAT call).
    Skipped,
}

/// Result of a single [`optimize_window`] call.
#[derive(Clone, Debug)]
pub struct LnsResult {
    pub status: LnsStatus,
    pub network: Option<Network>,
    pub old_size: usize,
    pub new_size: usize,
    pub old_depth: usize,
    pub new_depth: usize,
    pub window_k: usize,
    pub active_wires: usize,
    pub op_size: usize,
    pub failing_ps_count: usize,
    pub final_test_count: usize,
    /// Number of external Knuth TAOCP 5.3.4 Ex. 16 `{S_π}` suffix variants attempted after base `UNSAT`.
    pub knuth_orbit_attempted: usize,
    /// `true` iff an `Improved` result was produced via a non-identity Knuth `{S_π}` suffix variant.
    pub knuth_orbit_hit: bool,
    pub telemetry: SatTelemetry,
}

/// Segment inside an extracted window (enables exact handling of crossing gates in `WireSubset`).
#[derive(Clone, Debug)]
enum MidSegment {
    /// Mutable slot region of `slot_count` sequential comparators over `active_wires`.
    MutableSlots {
        target_cap: usize,
    },
    /// Mutable parallel layer region of `num_layers` layers over `active_wires`.
    /// When `fixed_after_layer` is non-empty (`WireSubset` layer-interleaved mode), layer `l`
    /// pins any wire in `pinned_local[l]` to `unused=true` (excluded from `layer_u_lits`) and
    /// applies `fixed_after_layer[l]` (crossing + pure-outside gates from original layer `l`)
    /// immediately after layer `l`'s mutable gates — zero segment fragmentation, exact depth,
    /// and exact `Dual-Totalizer` cardinality.
    MutableLayers {
        num_layers: usize,
        fixed_after_layer: Vec<Vec<Comparator>>,
        pinned_local: Vec<Vec<bool>>,
        orig_mut_by_layer: Vec<Vec<Comparator>>,
    },
    /// Exact fixed crossing comparator between mutable regions.
    FixedGate(Comparator),
}

struct ExtractedWindow {
    n: usize,
    prefix: Vec<Comparator>,
    segments: Vec<MidSegment>,
    suffix: Vec<Comparator>,
    active_wires: Vec<u8>,
    window_k: usize,
    target_k: usize,
    orig_mid_flat: Vec<Comparator>,
    /// For non-trivial boundary duplicate prohibition: last comparator on each wire from `prefix`.
    prefix_last_on_wire: Vec<Option<Comparator>>,
    /// First comparator on each wire from `suffix`.
    suffix_first_on_wire: Vec<Option<Comparator>>,
    use_layer_form: bool,
    self_dual: bool,
    sym_mode: SymmetryMode,
    has_interleaved_fixed: bool,
}

fn compute_last_on_wire(n: usize, comps: &[Comparator]) -> Vec<Option<Comparator>> {
    let mut last = vec![None; n];
    for &c in comps {
        last[c.i as usize] = Some(c);
        last[c.j as usize] = Some(c);
    }
    last
}

fn compute_first_on_wire(n: usize, comps: &[Comparator]) -> Vec<Option<Comparator>> {
    let mut first = vec![None; n];
    for &c in comps {
        if first[c.i as usize].is_none() {
            first[c.i as usize] = Some(c);
        }
        if first[c.j as usize].is_none() {
            first[c.j as usize] = Some(c);
        }
    }
    first
}

fn extract_window(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
    sym_mode: SymmetryMode,
) -> Option<ExtractedWindow> {
    let n = net.n;
    let total = net.comparators.len();
    if total == 0 || n <= 1 {
        return None;
    }

    let mut interleaved_data: Option<(
        Vec<Vec<Comparator>>,
        Vec<Vec<Comparator>>,
        Vec<u8>,
    )> = None;
    let (prefix, mid_items, suffix, orig_layer_count, forced_wires, default_layer_form): (
        Vec<Comparator>,
        Vec<(bool, Comparator)>, // (is_mutable, comp)
        Vec<Comparator>,
        usize,
        Option<Vec<u8>>,
        bool,
    ) = match geom {
        WindowGeometry::ComparatorSlice { start, len } => {
            if *start >= total || *len == 0 {
                return None;
            }
            let end = (*start + *len).min(total);
            let p = net.comparators[..*start].to_vec();
            let m: Vec<(bool, Comparator)> = net.comparators[*start..end]
                .iter()
                .map(|&c| (true, c))
                .collect();
            let s = net.comparators[end..].to_vec();
            let ld = compute_depth(n, &net.comparators[*start..end]);
            (p, m, s, ld, None, false)
        }
        WindowGeometry::LayerSlice {
            start_layer,
            num_layers,
        } => {
            let layers = compute_layers(n, &net.comparators);
            if *start_layer >= layers.len() || *num_layers == 0 {
                return None;
            }
            let end_layer = (*start_layer + *num_layers).min(layers.len());
            let mut p = Vec::new();
            for l in &layers[..*start_layer] {
                p.extend_from_slice(l);
            }
            let mut m = Vec::new();
            for l in &layers[*start_layer..end_layer] {
                for &c in l {
                    m.push((true, c));
                }
            }
            let mut s = Vec::new();
            for l in &layers[end_layer..] {
                s.extend_from_slice(l);
            }
            (p, m, s, end_layer - *start_layer, None, true)
        }
        WindowGeometry::WireSubset {
            start_layer,
            end_layer,
            wires,
        } => {
            let layers = compute_layers(n, &net.comparators);
            if *start_layer >= layers.len() || *end_layer <= *start_layer {
                return None;
            }
            let end_l = (*end_layer).min(layers.len());
            let mut wmask = vec![false; n];
            let mut wset = Vec::new();
            for &w in wires {
                if (w as usize) < n && !wmask[w as usize] {
                    wmask[w as usize] = true;
                    wset.push(w);
                }
            }
            wset.sort_unstable();
            if wset.len() < 2 {
                return None;
            }

            let mut p = Vec::new();
            for l in &layers[..*start_layer] {
                p.extend_from_slice(l);
            }
            // Layer-interleaved representation for WireSubset: keep each layer's internal gates
            // mutable on `W \ pinned_l` and apply crossing + outside gates fixed at the end of
            // layer `l`. (Since original layer `l` is a parallel matching, `fixed_l` is disjoint
            // from `W \ pinned_l` and mutually disjoint -> exact depth & zero run fragmentation!)
            let mut m = Vec::new();
            let mut mut_by_l: Vec<Vec<Comparator>> = Vec::with_capacity(end_l - *start_layer);
            let mut fixed_by_l: Vec<Vec<Comparator>> = Vec::with_capacity(end_l - *start_layer);
            for l in &layers[*start_layer..end_l] {
                let mut ml = Vec::new();
                let mut fl = Vec::new();
                for &c in l {
                    let in_i = wmask[c.i as usize];
                    let in_j = wmask[c.j as usize];
                    if in_i && in_j {
                        m.push((true, c));
                        ml.push(c);
                    } else {
                        m.push((false, c));
                        fl.push(c);
                    }
                }
                mut_by_l.push(ml);
                fixed_by_l.push(fl);
            }
            let mut s = Vec::new();
            for l in &layers[end_l..] {
                s.extend_from_slice(l);
            }
            interleaved_data = Some((mut_by_l, fixed_by_l, wset.clone()));
            (p, m, s, end_l - *start_layer, Some(wset), true)
        }
    };

    let orig_mid_flat: Vec<Comparator> = mid_items
        .iter()
        .filter_map(|&(is_mut, c)| is_mut.then_some(c))
        .collect();
    let window_k = orig_mid_flat.len();
    if window_k == 0 {
        return None;
    }

    let target_k = match cfg.mode {
        LnsMode::ReduceSize { target_drop } => {
            if target_drop == 0 || target_drop > window_k {
                return None;
            }
            window_k - target_drop
        }
        LnsMode::NeutralJump => window_k,
        LnsMode::ReduceDepth { .. } => window_k,
        LnsMode::CompressDepth { target_delta, .. } => {
            let tk = (window_k as isize) + target_delta;
            if tk < 0 {
                return None;
            }
            tk as usize
        }
    };

    // Arbitrary low-cut WireSubset cones are not mirror-closed; always force SymmetryMode::None.
    let eff_req_sym = if interleaved_data.is_some() {
        SymmetryMode::None
    } else {
        sym_mode
    };
    let self_dual_req = matches!(eff_req_sym, SymmetryMode::StrictSelfDual);

    // Determine active wires for mutable segments (close under wire reversal only if StrictSelfDual).
    let active_wires: Vec<u8> = if let Some(fw) = forced_wires {
        fw
    } else {
        let mut mask = vec![false; n];
        for &c in &orig_mid_flat {
            mask[c.i as usize] = true;
            mask[c.j as usize] = true;
            if self_dual_req {
                mask[n - 1 - c.i as usize] = true;
                mask[n - 1 - c.j as usize] = true;
            }
        }
        if cfg.allow_extra_wires > 0 {
            let mut added = 0usize;
            for i in 0..n {
                if added >= cfg.allow_extra_wires {
                    break;
                }
                if !mask[i] {
                    let near_active = (i > 0 && mask[i - 1]) || (i + 1 < n && mask[i + 1]);
                    if near_active {
                        mask[i] = true;
                        if self_dual_req {
                            mask[n - 1 - i] = true;
                        }
                        added += 1;
                    }
                }
            }
        }
        (0..n).filter(|&i| mask[i]).map(|i| i as u8).collect()
    };

    if active_wires.len() < 2 {
        return None;
    }

    let use_layer_form = self_dual_req
        || matches!(eff_req_sym, SymmetryMode::NearSelfDual { .. })
        || match (cfg.encoding, cfg.mode) {
            (WindowEncoding::Slot, _) => false,
            (WindowEncoding::Layer, _) => true,
            (WindowEncoding::Auto, LnsMode::ReduceDepth { .. } | LnsMode::CompressDepth { .. }) => {
                true
            }
            (WindowEncoding::Auto, _) => default_layer_form,
        };

    // Group contiguous mutable items into segments separated by any FixedGate.
    let mut segments: Vec<MidSegment> = Vec::new();
    let mut curr_mut: Vec<Comparator> = Vec::new();
    let mut mutable_group_count = 0usize;
    for &(is_mut, _) in &mid_items {
        if is_mut {
            mutable_group_count += 1;
        }
    }
    let _ = mutable_group_count;

    // Count runs so we can apply `target_drop` cleanly to the largest mutable run (or total layer cap).
    let mut raw_runs: Vec<(bool, Vec<Comparator>)> = Vec::new();
    for &(is_mut, c) in &mid_items {
        if is_mut {
            curr_mut.push(c);
        } else {
            if !curr_mut.is_empty() {
                raw_runs.push((true, std::mem::take(&mut curr_mut)));
            }
            raw_runs.push((false, vec![c]));
        }
    }
    if !curr_mut.is_empty() {
        raw_runs.push((true, curr_mut));
    }

    // Fast path for WireSubset cones in Layer form: single contiguous MutableLayers block
    // with per-layer pinned crossing wires and interleaved fixed gates (zero fragmentation).
    let mut has_interleaved_fixed = false;
    let mut prefix = prefix;
    let mut suffix = suffix;
    if use_layer_form
        && extra_layers == 0
        && !matches!(
            cfg.mode,
            LnsMode::ReduceDepth { .. } | LnsMode::CompressDepth { .. }
        )
        && let Some((mut_by_l, fixed_by_l, cone_wires)) = interleaved_data
    {
        let num_layers = mut_by_l.len();
        if num_layers == 0 {
            return None;
        }
        let mut w_to_local = vec![None; n];
        for (idx, &w) in cone_wires.iter().enumerate() {
            w_to_local[w as usize] = Some(idx);
        }
        let mut pinned_local: Vec<Vec<bool>> = Vec::with_capacity(num_layers);
        for fl in &fixed_by_l {
            let mut pinned = vec![false; cone_wires.len()];
            for &c in fl {
                if let Some(li) = w_to_local[c.i as usize] {
                    pinned[li] = true;
                }
                if let Some(lj) = w_to_local[c.j as usize] {
                    pinned[lj] = true;
                }
            }
            pinned_local.push(pinned);
        }
        has_interleaved_fixed = fixed_by_l.iter().any(|fl| !fl.is_empty());
        segments.push(MidSegment::MutableLayers {
            num_layers,
            fixed_after_layer: fixed_by_l,
            pinned_local,
            orig_mut_by_layer: mut_by_l,
        });
    } else {
        // Trim leading/trailing FixedGates into prefix/suffix!
        let mut start_idx = 0usize;
        let mut end_idx = raw_runs.len();
        while start_idx < end_idx && !raw_runs[start_idx].0 {
            prefix.extend_from_slice(&raw_runs[start_idx].1);
            start_idx += 1;
        }
        while end_idx > start_idx && !raw_runs[end_idx - 1].0 {
            let mut g = raw_runs[end_idx - 1].1.clone();
            g.append(&mut suffix);
            suffix = g;
            end_idx -= 1;
        }
        let runs = &raw_runs[start_idx..end_idx];
        if runs.is_empty() {
            return None;
        }

        if use_layer_form && runs.len() == 1 && runs[0].0 {
            let num_layers = match cfg.mode {
                LnsMode::ReduceDepth { max_layers } | LnsMode::CompressDepth { max_layers, .. } => {
                    max_layers
                }
                _ => orig_layer_count.saturating_add(extra_layers),
            };
            if num_layers == 0 {
                return None;
            }
            segments.push(MidSegment::MutableLayers {
                num_layers,
                fixed_after_layer: Vec::new(),
                pinned_local: Vec::new(),
                orig_mut_by_layer: Vec::new(),
            });
        } else if runs.len() == 1 && runs[0].0 {
            segments.push(MidSegment::MutableSlots {
                target_cap: target_k,
            });
        } else {
            // Multiple runs separated by crossing FixedGates (Slot fallback).
            let mut largest_mut_idx = None;
            let mut largest_mut_len = 0usize;
            for (idx, (is_mut, comps)) in runs.iter().enumerate() {
                if *is_mut && comps.len() > largest_mut_len {
                    largest_mut_len = comps.len();
                    largest_mut_idx = Some(idx);
                }
            }
            for (idx, (is_mut, comps)) in runs.iter().enumerate() {
                if *is_mut {
                    if use_layer_form {
                        let base_l = compute_depth(n, comps).max(1);
                        let bonus = if Some(idx) == largest_mut_idx
                            && !matches!(
                                cfg.mode,
                                LnsMode::ReduceDepth { .. } | LnsMode::CompressDepth { .. }
                            )
                        {
                            extra_layers
                        } else {
                            0
                        };
                        segments.push(MidSegment::MutableLayers {
                            num_layers: base_l.saturating_add(bonus),
                            fixed_after_layer: Vec::new(),
                            pinned_local: Vec::new(),
                            orig_mut_by_layer: Vec::new(),
                        });
                    } else {
                        segments.push(MidSegment::MutableSlots {
                            target_cap: comps.len(),
                        });
                    }
                } else {
                    for &g in comps {
                        segments.push(MidSegment::FixedGate(g));
                    }
                }
            }
        }
    }

    let prefix_last_on_wire = compute_last_on_wire(n, &prefix);
    let suffix_first_on_wire = compute_first_on_wire(n, &suffix);

    let eff_sym_mode = if use_layer_form && !has_interleaved_fixed {
        eff_req_sym
    } else {
        SymmetryMode::None
    };

    Some(ExtractedWindow {
        n,
        prefix,
        segments,
        suffix,
        active_wires,
        window_k,
        target_k,
        orig_mid_flat,
        prefix_last_on_wire,
        suffix_first_on_wire,
        use_layer_form,
        self_dual: matches!(eff_sym_mode, SymmetryMode::StrictSelfDual),
        sym_mode: eff_sym_mode,
        has_interleaved_fixed,
    })
}

enum EncodedSegment {
    Slots {
        /// `slot_lits[t]` = list of `(Comparator, Lit)` choices for slot `t`.
        slot_lits: Vec<Vec<(Comparator, Lit)>>,
        /// Optional unused literal per slot (only when multiple runs allow dropping inside a run).
        #[allow(dead_code)]
        unused_lits: Vec<Option<Lit>>,
        /// `wire_unused[t][local_idx]` is true iff no comparator in slot `t` touches `active_wires[local_idx]`.
        /// Replaces O(m^3) per-gate passthrough clauses with O(m) clauses per test vector.
        wire_unused: Vec<Vec<Lit>>,
    },
    Layers {
        /// `layer_lits[l]` = list of `(Comparator, Lit)` in layer `l`.
        layer_lits: Vec<Vec<(Comparator, Lit)>>,
        /// `unused[l][local_wire_idx]`.
        unused: Vec<Vec<Lit>>,
        /// Optional fixed crossing + outside gates executed after layer `l` (`WireSubset` cones).
        fixed_after_layer: Vec<Vec<Comparator>>,
        /// Exact original mutable gates per layer (for blocking clause when interleaved fixed gates exist).
        orig_mut_by_layer: Vec<Vec<Comparator>>,
    },
    Fixed(Comparator),
}

struct WindowTopology {
    n: usize,
    active_wires: Vec<u8>,
    wire_to_local: Vec<Option<usize>>,
    segments: Vec<EncodedSegment>,
    all_gate_lits: Vec<Lit>,
    /// Optional primary assumption literal from `Dual-Totalizer` (`sum(u) >= s_primary`).
    card_assump_primary: Option<Lit>,
    /// Optional relaxed assumption literal for warm Phase-B neutral jump (`sum(u) >= s_neutral`).
    card_assump_neutral: Option<Lit>,
    /// True when warm Phase-B relaxation (`reduce -> neutral`) is armed on this topology.
    card_warm_neutral_armed: bool,
}

impl WindowTopology {
    fn decode(&self, model: &[bool]) -> Vec<Comparator> {
        let mut out = Vec::new();
        for seg in &self.segments {
            match seg {
                EncodedSegment::Slots { slot_lits, .. } => {
                    for choices in slot_lits {
                        for &(c, lit) in choices {
                            if model[lit.var_idx()] {
                                out.push(c);
                                break;
                            }
                        }
                    }
                }
                EncodedSegment::Layers {
                    layer_lits,
                    fixed_after_layer,
                    ..
                } => {
                    for (l, choices) in layer_lits.iter().enumerate() {
                        for &(c, lit) in choices {
                            if model[lit.var_idx()] {
                                out.push(c);
                            }
                        }
                        if let Some(fl) = fixed_after_layer.get(l) {
                            out.extend_from_slice(fl);
                        }
                    }
                }
                EncodedSegment::Fixed(c) => out.push(*c),
            }
        }
        out
    }

    fn blocking_clause(&self, model: &[bool]) -> Vec<Lit> {
        let mut cl = Vec::with_capacity(self.all_gate_lits.len());
        for &lit in &self.all_gate_lits {
            cl.push(if model[lit.var_idx()] { !lit } else { lit });
        }
        cl
    }

    /// Freezes topology variables referenced across incremental CEGAR rounds so Gear-2 BVE
    /// never eliminates and restores them via `recon_stack` scans.
    fn freeze_vars(&self, cnf: &mut CnfBuilder) {
        cnf.sync_live_vars();
        for &lit in &self.all_gate_lits {
            cnf.freeze_var_unchecked(lit);
        }
        for seg in &self.segments {
            match seg {
                EncodedSegment::Slots { wire_unused, .. } => {
                    for row in wire_unused {
                        for &lit in row {
                            cnf.freeze_var_unchecked(lit);
                        }
                    }
                }
                EncodedSegment::Layers { unused, .. } => {
                    for row in unused {
                        for &lit in row {
                            cnf.freeze_var_unchecked(lit);
                        }
                    }
                }
                EncodedSegment::Fixed(_) => {}
            }
        }
        if let Some(lit) = self.card_assump_primary {
            cnf.freeze_var_unchecked(lit);
        }
        if let Some(lit) = self.card_assump_neutral {
            cnf.freeze_var_unchecked(lit);
        }
    }
}

fn build_window_topology(
    cnf: &mut CnfBuilder,
    win: &ExtractedWindow,
    cfg: &LnsConfig,
    pair_info: &[(Comparator, bool)],
    const_wires: &[Option<bool>],
) -> WindowTopology {
    let n = win.n;
    let m = win.active_wires.len();
    let mut wire_to_local = vec![None; n];
    for (idx, &w) in win.active_wires.iter().enumerate() {
        wire_to_local[w as usize] = Some(idx);
    }

    // Identify boundary constant wires that can NEVER change value across any layer of M':
    // a prefix [0..k_zero) of wires always 0 on O(P)_unsorted can never receive a 1 from above,
    // and a suffix [k_one..n) of wires always 1 on O(P)_unsorted can never receive a 0 from below.
    let mut k_zero = 0usize;
    while k_zero < const_wires.len() && const_wires[k_zero] == Some(false) {
        k_zero += 1;
    }
    let mut k_one = const_wires.len();
    while k_one > 0 && const_wires[k_one - 1] == Some(true) {
        k_one -= 1;
    }
    // Soundness guard for WireSubset interleaved crossing gates: a wire that was constant
    // on entry can become non-constant after any crossing gate in layer `l' < l` touches it.
    let is_perm_dead_wire = |wi: usize| -> bool {
        if win.has_interleaved_fixed {
            return false;
        }
        let raw = wi < k_zero || wi >= k_one;
        if win.self_dual {
            let mw = n - 1 - wi;
            raw && (mw < k_zero || mw >= k_one)
        } else {
            raw
        }
    };

    let multiple_mutable = win
        .segments
        .iter()
        .filter(|s| !matches!(s, MidSegment::FixedGate(_)))
        .count()
        > 1;
    let allow_unused_slots = multiple_mutable;

    let mut segments = Vec::with_capacity(win.segments.len());
    let mut all_gate_lits = Vec::new();
    // For compact exact Layer-form Dual-Totalizer cardinality:
    //   standard mode: sum(u) == N - 2 * (#gates) >= N - 2 * target_k
    //   self-dual mode: sum(u_orbit) == N_o - #gates >= N_o - target_k
    let mut layer_u_lits: Vec<Lit> = Vec::new();
    let mut pair_fires_map = vec![vec![true; n]; n];
    for &(c, fires) in pair_info {
        pair_fires_map[c.i as usize][c.j as usize] = fires;
    }

    for (seg_idx, seg) in win.segments.iter().enumerate() {
        let is_first_seg = seg_idx == 0;
        let is_last_seg = seg_idx + 1 == win.segments.len();

        match seg {
            MidSegment::FixedGate(c) => {
                segments.push(EncodedSegment::Fixed(*c));
            }
            MidSegment::MutableSlots { target_cap, .. } => {
                let mut slot_lits: Vec<Vec<(Comparator, Lit)>> = Vec::with_capacity(*target_cap);
                let mut unused_lits: Vec<Option<Lit>> = Vec::with_capacity(*target_cap);
                let mut wire_unused: Vec<Vec<Lit>> = Vec::with_capacity(*target_cap);

                for t in 0..*target_cap {
                    let mut choices = Vec::with_capacity(pair_info.len());
                    let mut eo_lits = Vec::with_capacity(pair_info.len() + 1);
                    for &(c, fires_entry) in pair_info {
                        // Prune dead-on-entry comparator in very first slot of window.
                        if is_first_seg && t == 0 && !fires_entry {
                            continue;
                        }
                        // Prune immediate duplicate of prefix's last comparator on untouched wires.
                        if is_first_seg
                            && t == 0
                            && win.prefix_last_on_wire[c.i as usize] == Some(c)
                            && win.prefix_last_on_wire[c.j as usize] == Some(c)
                        {
                            continue;
                        }
                        // Prune immediate duplicate of suffix's first comparator on untouched wires.
                        if is_last_seg
                            && t + 1 == *target_cap
                            && win.suffix_first_on_wire[c.i as usize] == Some(c)
                            && win.suffix_first_on_wire[c.j as usize] == Some(c)
                        {
                            continue;
                        }
                        let lit = cnf.new_var();
                        choices.push((c, lit));
                        eo_lits.push(lit);
                        all_gate_lits.push(lit);
                    }
                    let u_lit = if allow_unused_slots {
                        let u = cnf.new_var();
                        eo_lits.push(u);
                        Some(u)
                    } else {
                        None
                    };
                    if eo_lits.is_empty() {
                        cnf.add_clause(&[]);
                    } else {
                        encode_exactly_one(cnf, &eo_lits);
                    }
                    // Build O(m) topology-level wire-unused indicators for slot `t`:
                    // `uw` is true iff no comparator in `choices` touches wire `w`.
                    let mut w_unused_t = Vec::with_capacity(m);
                    for &w in &win.active_wires {
                        let uw = cnf.new_var();
                        let mut clause = Vec::with_capacity(m + 1);
                        clause.push(uw);
                        for &(c, gl) in &choices {
                            if c.i == w || c.j == w {
                                cnf.add_binary(!gl, !uw);
                                clause.push(gl);
                            }
                        }
                        cnf.add_clause(&clause);
                        w_unused_t.push(uw);
                    }

                    slot_lits.push(choices);
                    unused_lits.push(u_lit);
                    wire_unused.push(w_unused_t);
                }

                // Symmetry breaking between consecutive slots:
                // 1. Trailing unused slots (u[t] => u[t+1]).
                // 2. Forbid identical consecutive comparators.
                // 3. Canonical lex order on disjoint consecutive comparators.
                for t in 0..target_cap.saturating_sub(1) {
                    if let (Some(ut), Some(ut1)) = (unused_lits[t], unused_lits[t + 1]) {
                        cnf.add_binary(!ut, ut1);
                    }
                    for &(c1, l1) in &slot_lits[t] {
                        for &(c2, l2) in &slot_lits[t + 1] {
                            if c1 == c2 {
                                cnf.add_binary(!l1, !l2);
                            } else if c1.disjoint(c2) && (c1.i, c1.j) > (c2.i, c2.j) {
                                cnf.add_binary(!l1, !l2);
                            }
                        }
                    }
                }

                segments.push(EncodedSegment::Slots {
                    slot_lits,
                    unused_lits,
                    wire_unused,
                });
            }
            MidSegment::MutableLayers {
                num_layers,
                fixed_after_layer,
                pinned_local,
                orig_mut_by_layer,
            } => {
                let mut layer_lits: Vec<Vec<(Comparator, Lit)>> = Vec::with_capacity(*num_layers);
                let mut unused: Vec<Vec<Lit>> = Vec::with_capacity(*num_layers);
                let is_pinned = |l: usize, local_idx: usize| -> bool {
                    pinned_local
                        .get(l)
                        .and_then(|row| row.get(local_idx))
                        .copied()
                        .unwrap_or(false)
                };

                for l in 0..*num_layers {
                    let mut u_layer = vec![Lit::pos(0); m];
                    for (local_idx, &w) in win.active_wires.iter().enumerate() {
                        let wi = w as usize;
                        let mw = n - 1 - wi;
                        if win.self_dual
                            && mw < wi
                            && let Some(mlocal) = wire_to_local[mw]
                        {
                            u_layer[local_idx] = u_layer[mlocal];
                        } else {
                            let ulit = cnf.new_var();
                            u_layer[local_idx] = ulit;
                            // Pinned crossing wires are occupied by fixed_after_layer[l] -> force
                            // mutable-layer passthrough true and exclude from Dual-Totalizer count.
                            if is_pinned(l, local_idx) {
                                cnf.add_unit(ulit);
                            } else if win.self_dual && n % 2 == 1 && wi == n / 2 {
                                // For odd n in strict self-dual mode, center wire cannot pair in parallel -> always idle.
                                cnf.add_unit(ulit);
                            } else {
                                layer_u_lits.push(ulit);
                            }
                        }
                    }

                    let mut choices = Vec::with_capacity(pair_info.len());
                    let mut canonical_lit: std::collections::HashMap<Comparator, Lit> =
                        std::collections::HashMap::new();
                    for &(c, fires_entry) in pair_info {
                        // Exclude pairs touching any crossing-pinned wire in this layer.
                        if let (Some(li), Some(lj)) = (
                            wire_to_local[c.i as usize],
                            wire_to_local[c.j as usize],
                        ) {
                            if is_pinned(l, li) || is_pinned(l, lj) {
                                continue;
                            }
                        }
                        let mc = mirror_comparator(n, c);
                        // Under self-dual mode, odd-n center wire cannot participate in any layer.
                        if win.self_dual && n % 2 == 1 && (c.i as usize == n / 2 || c.j as usize == n / 2) {
                            continue;
                        }
                        if is_first_seg
                            && (is_perm_dead_wire(c.i as usize) || is_perm_dead_wire(c.j as usize))
                        {
                            continue;
                        }
                        let is_dead_entry = if win.self_dual {
                            !fires_entry && !pair_fires_map[mc.i as usize][mc.j as usize]
                        } else {
                            !fires_entry
                        };
                        if is_first_seg && l == 0 && is_dead_entry {
                            continue;
                        }
                        let dup_prefix = win.prefix_last_on_wire[c.i as usize] == Some(c)
                            && win.prefix_last_on_wire[c.j as usize] == Some(c);
                        let dup_prefix_m = win.prefix_last_on_wire[mc.i as usize] == Some(mc)
                            && win.prefix_last_on_wire[mc.j as usize] == Some(mc);
                        if is_first_seg
                            && l == 0
                            && (if win.self_dual {
                                dup_prefix && dup_prefix_m
                            } else {
                                dup_prefix
                            })
                        {
                            continue;
                        }
                        let dup_suffix = win.suffix_first_on_wire[c.i as usize] == Some(c)
                            && win.suffix_first_on_wire[c.j as usize] == Some(c);
                        let dup_suffix_m = win.suffix_first_on_wire[mc.i as usize] == Some(mc)
                            && win.suffix_first_on_wire[mc.j as usize] == Some(mc);
                        if is_last_seg
                            && l + 1 == *num_layers
                            && (if win.self_dual {
                                dup_suffix && dup_suffix_m
                            } else {
                                dup_suffix
                            })
                        {
                            continue;
                        }
                        let lit = if win.self_dual {
                            let canon = if (mc.i, mc.j) < (c.i, c.j) { mc } else { c };
                            if let Some(&existing) = canonical_lit.get(&canon) {
                                existing
                            } else {
                                let nl = cnf.new_var();
                                canonical_lit.insert(canon, nl);
                                all_gate_lits.push(nl);
                                nl
                            }
                        } else {
                            let nl = cnf.new_var();
                            all_gate_lits.push(nl);
                            nl
                        };
                        choices.push((c, lit));
                    }

                    // Exactly-one per active wire in layer l (only canonical half when self-dual).
                    for (local_idx, &w) in win.active_wires.iter().enumerate() {
                        let wi = w as usize;
                        let mw = n - 1 - wi;
                        if win.self_dual && mw < wi && wire_to_local[mw].is_some() {
                            continue;
                        }
                        if win.self_dual && n % 2 == 1 && wi == n / 2 {
                            continue;
                        }
                        if is_pinned(l, local_idx) {
                            continue;
                        }
                        let mut incident = Vec::with_capacity(m);
                        incident.push(u_layer[local_idx]);
                        for &(c, lit) in &choices {
                            if c.i == w || c.j == w {
                                incident.push(lit);
                            }
                        }
                        encode_exactly_one(cnf, &incident);
                    }

                    layer_lits.push(choices);
                    unused.push(u_layer);
                }

                // Consecutive duplicate forbidding + ASAP-push canonicalization.
                for l in 0..num_layers.saturating_sub(1) {
                    for &(c1, l1) in &layer_lits[l] {
                        for &(c2, l2) in &layer_lits[l + 1] {
                            if c1 == c2 {
                                if l1 != l2 {
                                    cnf.add_binary(!l1, !l2);
                                } else {
                                    cnf.add_unit(!l1);
                                }
                            }
                        }
                    }
                    for &(c2, l2) in &layer_lits[l + 1] {
                        if let (Some(li), Some(lj)) = (
                            wire_to_local[c2.i as usize],
                            wire_to_local[c2.j as usize],
                        ) {
                            // CRITICAL: skip ASAP-push if either endpoint was occupied by a crossing
                            // gate in layer `l` (its mutable-layer `unused[l]` is unit true!).
                            if is_pinned(l, li) || is_pinned(l, lj) {
                                continue;
                            }
                            cnf.add_ternary(!unused[l][li], !unused[l][lj], !l2);
                        }
                    }
                }

                // Sound Layer-1 dead-on-entry propagation:
                // If (a, b) is dead on entry (v_a <= v_b for all unsorted v in O(P)),
                // then after layer 0 it remains dead in layer 1 whenever NO layer-0 gate
                // has `a` as its max endpoint (c, a) AND NO layer-0 gate has `b` as its
                // min endpoint (b, d).
                // Clause: (has_l0_max[a] | has_l0_min[b] | !g[1][a][b]).
                // Under self-dual mode, when both c and mirror(c) are dead on entry, the
                // condition is self-dual invariant (max on a <-> min on n-1-a).
                if is_first_seg && *num_layers >= 2 && cfg.use_l1_dead_prop {
                    let mut has_l0_max: Vec<Option<Lit>> = vec![None; m];
                    let mut has_l0_min: Vec<Option<Lit>> = vec![None; m];
                    let mut max_in: Vec<Vec<Lit>> = vec![Vec::new(); m];
                    let mut min_out: Vec<Vec<Lit>> = vec![Vec::new(); m];
                    for &(c, lit) in &layer_lits[0] {
                        if let Some(lj) = wire_to_local[c.j as usize] {
                            max_in[lj].push(lit);
                        }
                        if let Some(li) = wire_to_local[c.i as usize] {
                            min_out[li].push(lit);
                        }
                    }
                    for local in 0..m {
                        if !max_in[local].is_empty() {
                            let v = cnf.new_var();
                            let mut cl = Vec::with_capacity(max_in[local].len() + 1);
                            cl.push(!v);
                            cl.extend_from_slice(&max_in[local]);
                            cnf.add_clause(&cl);
                            has_l0_max[local] = Some(v);
                        }
                        if !min_out[local].is_empty() {
                            let v = cnf.new_var();
                            let mut cl = Vec::with_capacity(min_out[local].len() + 1);
                            cl.push(!v);
                            cl.extend_from_slice(&min_out[local]);
                            cnf.add_clause(&cl);
                            has_l0_min[local] = Some(v);
                        }
                    }
                    for &(c, l1) in &layer_lits[1] {
                        let mc = mirror_comparator(n, c);
                        let is_dead_entry = if win.self_dual {
                            !pair_fires_map[c.i as usize][c.j as usize]
                                && !pair_fires_map[mc.i as usize][mc.j as usize]
                        } else {
                            !pair_fires_map[c.i as usize][c.j as usize]
                        };
                        if !is_dead_entry {
                            continue;
                        }
                        if let (Some(li), Some(lj)) = (
                            wire_to_local[c.i as usize],
                            wire_to_local[c.j as usize],
                        ) {
                            // If either endpoint was touched by a crossing gate in layer 0,
                            // treat it as potentially modified (skip pruning in layer 1).
                            if is_pinned(0, li) || is_pinned(0, lj) {
                                continue;
                            }
                            match (has_l0_max[li], has_l0_min[lj]) {
                                (None, None) => cnf.add_unit(!l1),
                                (Some(a), None) => cnf.add_binary(a, !l1),
                                (None, Some(b)) => cnf.add_binary(b, !l1),
                                (Some(a), Some(b)) => cnf.add_ternary(a, b, !l1),
                            }
                        }
                    }
                }

                segments.push(EncodedSegment::Layers {
                    layer_lits,
                    unused,
                    fixed_after_layer: fixed_after_layer.clone(),
                    orig_mut_by_layer: orig_mut_by_layer.clone(),
                });
                // For NearSelfDual (e.g. odd-N), keep middle wire m=(n-1)/2 active and enforce
                // a bounded Sinz cardinality cap on non-mid non-self-mirror reflection defects.
                if let SymmetryMode::NearSelfDual { sym_defect, lag1 } = win.sym_mode {
                    if let Some(EncodedSegment::Layers { layer_lits, .. }) = segments.last() {
                        encode_near_self_dual_defect(cnf, n, layer_lits, sym_defect, lag1);
                    }
                }
            }
        }
    }

    // Global exact size cap:
    // - Pure Layer form: compact Dual-Totalizer on idle-wire literals `sum(u) >= slack`
    //   (3.2x..11.1x fewer vars/clauses than Sinz on active wires, O(log n) propagation depth,
    //   and supports zero-rebuild assumption-based `reduce -> neutral` relaxation).
    // - Slot fallback: Sinz on gate literals.
    let mut card_assump_primary: Option<Lit> = None;
    let mut card_assump_neutral: Option<Lit> = None;
    let mut card_warm_neutral_armed = false;

    if win.use_layer_form && !layer_u_lits.is_empty() {
        let n_u = layer_u_lits.len();
        let req_idle = |max_gates: usize| -> usize {
            let active_cap = if win.self_dual {
                max_gates
            } else {
                max_gates.saturating_mul(2)
            };
            n_u.saturating_sub(active_cap)
        };
        let s_primary = req_idle(win.target_k);
        let want_warm_neutral = cfg.warm_neutral_after_unsat_ms.is_some()
            && cfg.portfolio_threads <= 1
            && !multiple_mutable
            && matches!(cfg.mode, LnsMode::ReduceSize { target_drop: 1 });

        if want_warm_neutral && s_primary > 0 {
            let s_neutral = req_idle(win.window_k);
            let tot = encode_at_least_k_totalizer(cnf, &layer_u_lits, s_primary);
            if s_primary <= tot.len() {
                card_assump_primary = Some(tot[s_primary - 1]);
                card_assump_neutral =
                    (s_neutral > 0 && s_neutral <= tot.len()).then(|| tot[s_neutral - 1]);
                card_warm_neutral_armed = true;
            } else {
                // Unreachable unless target_k was invalid; fall back to permanent UNSAT.
                cnf.add_clause(&[]);
            }
        } else if s_primary > 0 {
            let tot = encode_at_least_k_totalizer(cnf, &layer_u_lits, s_primary);
            if s_primary <= tot.len() {
                cnf.add_unit(tot[s_primary - 1]);
            } else {
                cnf.add_clause(&[]);
            }
        }
    } else if (!win.use_layer_form || multiple_mutable) && win.target_k < all_gate_lits.len() {
        encode_at_most_k_sinz(cnf, &all_gate_lits, win.target_k);
    }

    // In NeutralJump mode, forbid the exact original comparator sequence (if representable).
    if matches!(cfg.mode, LnsMode::NeutralJump) {
        add_original_window_blocking_clause(cnf, win, &segments);
    }

    WindowTopology {
        n,
        active_wires: win.active_wires.clone(),
        wire_to_local,
        segments,
        all_gate_lits,
        card_assump_primary,
        card_assump_neutral,
        card_warm_neutral_armed,
    }
}

/// Encodes the partial or staggered (`lag <= 1`) reflection-defect budget `sum(d) <= sym_defect`
/// for non-middle, non-self-mirror comparator literals in a `MutableLayers` block.
///
/// Soundness invariants:
/// - For odd `n`, comparators touching the center wire `m = n / 2` are never penalized.
/// - Self-mirror comparators `(i, n - 1 - i)` are never penalized.
/// - `g(l, c)` and `g(l, mirror(c))` remain distinct variables, so callers MUST NOT skip
///   `dual(v)` counterexamples when `sym_defect > 0` (enforced by `win.self_dual == false`).
fn encode_near_self_dual_defect(
    cnf: &mut CnfBuilder,
    n: usize,
    layer_lits: &[Vec<(Comparator, Lit)>],
    sym_defect: usize,
    lag1: bool,
) {
    let mid = n / 2;
    let is_odd = (n & 1) == 1;
    let touches_mid = |c: Comparator| is_odd && (c.i as usize == mid || c.j as usize == mid);
    let mut defect_lits: Vec<Lit> = Vec::new();

    if !lag1 {
        for choices in layer_lits {
            let map: std::collections::HashMap<Comparator, Lit> =
                choices.iter().copied().collect();
            let mut seen_orb: HashSet<Comparator> = HashSet::new();
            for &(c, lit) in choices {
                let mc = mirror_comparator(n, c);
                if c == mc || touches_mid(c) {
                    continue;
                }
                let canon = if (mc.i, mc.j) < (c.i, c.j) { mc } else { c };
                if !seen_orb.insert(canon) {
                    continue;
                }
                if let Some(&mlit) = map.get(&mc) {
                    let d = cnf.new_var();
                    // Lower-bound implication d >= (lit XOR mlit); exactness unnecessary for sum(d) <= b.
                    cnf.add_ternary(!lit, mlit, d);
                    cnf.add_ternary(lit, !mlit, d);
                    defect_lits.push(d);
                } else {
                    // Mirror comparator is pruned (always 0 in this layer): defect iff `lit` fires.
                    defect_lits.push(lit);
                }
            }
        }
    } else {
        let maps: Vec<std::collections::HashMap<Comparator, Lit>> = layer_lits
            .iter()
            .map(|choices| choices.iter().copied().collect())
            .collect();
        let num_layers = layer_lits.len();
        for (li, choices) in layer_lits.iter().enumerate() {
            let lo = li.saturating_sub(1);
            let hi = (li + 1).min(num_layers.saturating_sub(1));
            for &(c, lit) in choices {
                let mc = mirror_comparator(n, c);
                if c == mc || touches_mid(c) {
                    continue;
                }
                let mut mirrors = Vec::with_capacity(3);
                for map in &maps[lo..=hi] {
                    if let Some(&mlit) = map.get(&mc) {
                        mirrors.push(mlit);
                    }
                }
                if mirrors.is_empty() {
                    defect_lits.push(lit);
                } else {
                    let d = cnf.new_var();
                    let mut cl = Vec::with_capacity(mirrors.len() + 2);
                    cl.push(!lit);
                    cl.push(d);
                    cl.extend_from_slice(&mirrors);
                    cnf.add_clause(&cl);
                    defect_lits.push(d);
                }
            }
        }
    }

    if sym_defect < defect_lits.len() {
        encode_at_most_k_sinz(cnf, &defect_lits, sym_defect);
    }
}

fn add_original_window_blocking_clause(
    cnf: &mut CnfBuilder,
    win: &ExtractedWindow,
    segments: &[EncodedSegment],
) {
    // Block the exact original comparator sequence in slot form, or exact original
    // comparator set across layers in layer form.
    let mut must_not_all: Vec<Lit> = Vec::new();
    let mut orig_cursor = 0usize;
    for seg in segments {
        match seg {
            EncodedSegment::Slots { slot_lits, .. } => {
                // Only block sequence if every original comparator is available in the corresponding slot.
                for choices in slot_lits {
                    if let Some(&orig_c) = win.orig_mid_flat.get(orig_cursor) {
                        orig_cursor += 1;
                        if let Some(&(_, lit)) = choices.iter().find(|&&(c, _)| c == orig_c) {
                            must_not_all.push(!lit);
                        } else {
                            return;
                        }
                    }
                }
            }
            EncodedSegment::Layers {
                layer_lits,
                orig_mut_by_layer,
                ..
            } => {
                // Use exact recorded mutable-gate layers when interleaved crossing gates exist,
                // avoiding ASAP shift mismatches from compute_layers(orig_mid_flat).
                let fallback_layers;
                let orig_layers: &[Vec<Comparator>] = if !orig_mut_by_layer.is_empty() {
                    orig_mut_by_layer.as_slice()
                } else {
                    fallback_layers = compute_layers(win.n, &win.orig_mid_flat);
                    fallback_layers.as_slice()
                };
                if orig_layers.len() > layer_lits.len() {
                    return;
                }
                for (l, orig_l) in orig_layers.iter().enumerate() {
                    let choices = &layer_lits[l];
                    for &orig_c in orig_l {
                        if let Some(&(_, lit)) = choices.iter().find(|&&(c, _)| c == orig_c) {
                            must_not_all.push(!lit);
                        } else {
                            return;
                        }
                    }
                }
            }
            EncodedSegment::Fixed(_) => {}
        }
    }
    if !must_not_all.is_empty() {
        cnf.add_clause(&must_not_all);
    }
}

/// Encodes one CEGAR test vector `x in O(P)` through `M' o S` with exact suffix equivalence!
/// Uses fixed stack arrays for `n <= 32` to eliminate per-slot/per-layer heap allocations.
fn encode_window_vector(
    cnf: &mut CnfBuilder,
    topo: &WindowTopology,
    suffix: &[Comparator],
    x: u32,
    use_monotone: bool,
) {
    let n = topo.n;
    debug_assert!(n <= 32, "encode_window_vector stack buffer supports n <= 32");
    let weight = x.count_ones() as usize;
    let pol = if weight * 2 >= n {
        MonotonePolarity::Upper
    } else {
        MonotonePolarity::Lower
    };
    let mut wires_buf = [Signal::Const(false); 32];
    for (i, slot) in wires_buf[..n].iter_mut().enumerate() {
        *slot = Signal::Const(((x >> i) & 1) != 0);
    }

    for seg in &topo.segments {
        match seg {
            EncodedSegment::Fixed(c) => {
                let i = c.i as usize;
                let j = c.j as usize;
                let (lo, hi) = if use_monotone {
                    encode_comparator_fixed_signal_monotone(cnf, wires_buf[i], wires_buf[j], pol)
                } else {
                    encode_comparator_fixed_signal(cnf, wires_buf[i], wires_buf[j])
                };
                wires_buf[i] = lo;
                wires_buf[j] = hi;
            }
            EncodedSegment::Slots {
                slot_lits,
                unused_lits: _,
                wire_unused,
            } => {
                for (t, choices) in slot_lits.iter().enumerate() {
                    let mut next_wires = wires_buf;
                    let mut touched = [false; 32];
                    for &(c, _) in choices {
                        touched[c.i as usize] = true;
                        touched[c.j as usize] = true;
                    }
                    // Fresh output variable only for active wires that can actually be touched.
                    for &w in &topo.active_wires {
                        let wi = w as usize;
                        if touched[wi] {
                            next_wires[wi] = Signal::Var(cnf.new_var());
                        }
                    }

                    // O(m) passthrough: if no gate in slot `t` touches `w`, `wire_unused[t][local]` is true.
                    for (local_idx, &w) in topo.active_wires.iter().enumerate() {
                        let wi = w as usize;
                        if let Signal::Var(out_w) = next_wires[wi] {
                            if use_monotone {
                                encode_passthrough_guarded_signal_monotone(
                                    cnf,
                                    wire_unused[t][local_idx],
                                    wires_buf[wi],
                                    out_w,
                                    pol,
                                );
                            } else {
                                encode_passthrough_guarded_signal(
                                    cnf,
                                    wire_unused[t][local_idx],
                                    wires_buf[wi],
                                    out_w,
                                );
                            }
                        }
                    }

                    // Guarded min/max only on the two endpoints of each comparator choice.
                    for &(c, gl) in choices {
                        let ci = c.i as usize;
                        let cj = c.j as usize;
                        if let (Signal::Var(oi), Signal::Var(oj)) = (next_wires[ci], next_wires[cj])
                        {
                            if use_monotone {
                                encode_comparator_guarded_signal_monotone(
                                    cnf,
                                    gl,
                                    wires_buf[ci],
                                    wires_buf[cj],
                                    oi,
                                    oj,
                                    pol,
                                );
                            } else {
                                encode_comparator_guarded_signal(
                                    cnf,
                                    gl,
                                    wires_buf[ci],
                                    wires_buf[cj],
                                    oi,
                                    oj,
                                );
                            }
                        }
                    }

                    wires_buf = next_wires;
                }
            }
            EncodedSegment::Layers {
                layer_lits,
                unused,
                fixed_after_layer,
                ..
            } => {
                for (l, choices) in layer_lits.iter().enumerate() {
                    let mut next_wires = wires_buf;
                    for &w in &topo.active_wires {
                        next_wires[w as usize] = Signal::Var(cnf.new_var());
                    }

                    // Unused wire passthrough.
                    for &w in &topo.active_wires {
                        let wi = w as usize;
                        let local = topo.wire_to_local[wi].expect("active wire mapped");
                        if let Signal::Var(out_w) = next_wires[wi] {
                            if use_monotone {
                                encode_passthrough_guarded_signal_monotone(
                                    cnf,
                                    unused[l][local],
                                    wires_buf[wi],
                                    out_w,
                                    pol,
                                );
                            } else {
                                encode_passthrough_guarded_signal(
                                    cnf,
                                    unused[l][local],
                                    wires_buf[wi],
                                    out_w,
                                );
                            }
                        }
                    }

                    // Guarded comparators.
                    for &(c, gl) in choices {
                        let ci = c.i as usize;
                        let cj = c.j as usize;
                        if let (Signal::Var(oi), Signal::Var(oj)) = (next_wires[ci], next_wires[cj])
                        {
                            if use_monotone {
                                encode_comparator_guarded_signal_monotone(
                                    cnf,
                                    gl,
                                    wires_buf[ci],
                                    wires_buf[cj],
                                    oi,
                                    oj,
                                    pol,
                                );
                            } else {
                                encode_comparator_guarded_signal(
                                    cnf,
                                    gl,
                                    wires_buf[ci],
                                    wires_buf[cj],
                                    oi,
                                    oj,
                                );
                            }
                        }
                    }

                    // Apply interleaved crossing + pure-outside gates fixed in original layer `l`.
                    // Because `fixed_after_layer[l]` is strictly disjoint from all mutable choices
                    // in layer `l`, order with respect to `choices` is exact and depth-preserving.
                    if let Some(fl) = fixed_after_layer.get(l) {
                        for &fc in fl {
                            let i = fc.i as usize;
                            let j = fc.j as usize;
                            let (lo, hi) = if use_monotone {
                                encode_comparator_fixed_signal_monotone(
                                    cnf,
                                    next_wires[i],
                                    next_wires[j],
                                    pol,
                                )
                            } else {
                                encode_comparator_fixed_signal(cnf, next_wires[i], next_wires[j])
                            };
                            next_wires[i] = lo;
                            next_wires[j] = hi;
                        }
                    }

                    wires_buf = next_wires;
                }
            }
        }
    }

    // Crucial optimization: chain fixed suffix S unconditionally with constant folding!
    if use_monotone {
        encode_fixed_suffix_and_assert_sorted_monotone(cnf, &mut wires_buf[..n], suffix, weight, pol);
    } else {
        encode_fixed_suffix_and_assert_sorted(cnf, &mut wires_buf[..n], suffix, weight);
    }
}

/// Runs Exact Window SAT-LNS on a single window geometry of `net`.
pub fn optimize_window(net: &Network, geom: &WindowGeometry, cfg: &LnsConfig) -> LnsResult {
    optimize_window_with_options(net, geom, cfg, 0, false)
}

/// Runs Exact Window SAT-LNS allowing up to `extra_layers` additional parallel layers
/// inside `M'` when using `Layer` encoding (e.g., trading `+1` local depth for `-1` comparator
/// while still respecting `cfg.max_depth_limit`).
pub fn optimize_window_with_extra_layers(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
) -> LnsResult {
    optimize_window_with_options(net, geom, cfg, extra_layers, false)
}

/// Runs Exact Window SAT-LNS with optional `extra_layers` and `self_dual` symmetry
/// (aliases `g(l, i, j)` with `g(l, n-1-j, n-1-i)`, uses compact orbit cardinality counter,
/// and skips redundant `dual(v)` vectors whenever the fixed suffix is itself self-dual).
pub fn optimize_window_with_options(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
    self_dual: bool,
) -> LnsResult {
    let mut selector = CegarSelector::new();
    optimize_window_with_selector(net, geom, cfg, extra_layers, self_dual, &mut selector)
}

/// Same as [`optimize_window_with_options`], reusing a caller-owned [`CegarSelector`] across
/// windows to avoid repeated `OutputBitset` and scratch-vector allocations on hot worker threads.
///
/// When `cfg.knuth_orbit_budget > 0` and the base window's Phase A proves `UNSAT` with remaining
/// time inside `cfg.window_timeout_ms`, enumerates up to `cfg.knuth_orbit_budget` distinct
/// `π' == id` Knuth TAOCP 5.3.4 Ex. 16 suffix variants `{S_π}` (preserving 100% constant-folded
/// fixed-suffix SAT and zero depth increase) and attempts each variant sequentially.
/// Every accepted `Improved` hit from a non-identity `{S_π}` variant passes both SWAR `2^N` and
/// standalone scalar `2^N` verification.
pub fn optimize_window_with_selector(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
    self_dual: bool,
    selector: &mut CegarSelector,
) -> LnsResult {
    let sym_mode = if self_dual {
        SymmetryMode::StrictSelfDual
    } else {
        SymmetryMode::None
    };
    optimize_window_with_symmetry(net, geom, cfg, extra_layers, sym_mode, selector)
}

/// Same as [`optimize_window_with_selector`], accepting an explicit [`SymmetryMode`]
/// (including [`SymmetryMode::NearSelfDual`] for odd-`N` partial/staggered reflection symmetry).
pub fn optimize_window_with_symmetry(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
    sym_mode: SymmetryMode,
    selector: &mut CegarSelector,
) -> LnsResult {
    let outer_start = Instant::now();
    let (mut base_res, phase_a_unsat, orig_suffix) = optimize_window_single_suffix(
        net,
        geom,
        cfg,
        extra_layers,
        sym_mode,
        None,
        selector,
    );

    if cfg.knuth_orbit_budget == 0
        || !phase_a_unsat
        || base_res.status == LnsStatus::Improved
        || matches!(cfg.mode, LnsMode::NeutralJump)
    {
        return base_res;
    }

    let Some(suffix) = orig_suffix else {
        return base_res;
    };
    if suffix.is_empty() {
        return base_res;
    }

    let orbit = enumerate_suffix_orbit(net.n, &suffix, cfg.knuth_orbit_budget);
    if orbit.is_empty() {
        return base_res;
    }

    let total_variants = orbit.len();
    let mut attempted = 0usize;
    for (idx, variant) in orbit.iter().enumerate() {
        let elapsed_ms = outer_start.elapsed().as_secs_f64() * 1000.0;
        let rem_ms = cfg.window_timeout_ms as f64 - elapsed_ms;
        if rem_ms < 120.0 {
            break;
        }
        let left = (total_variants - idx) as f64;
        let var_budget_ms = (rem_ms / left).max(120.0).min(rem_ms) as u64;

        let mut vcfg = cfg.clone();
        vcfg.knuth_orbit_budget = 0;
        vcfg.warm_neutral_after_unsat_ms = None;
        vcfg.window_timeout_ms = var_budget_ms;
        vcfg.round_timeout_ms = vcfg.round_timeout_ms.min(var_budget_ms);
        vcfg.portfolio_timeout_ms = vcfg.portfolio_timeout_ms.min(var_budget_ms);
        vcfg.seed = cfg
            .seed
            .wrapping_add(((idx as u64) + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93));

        attempted += 1;
        let (vres, _, _) = optimize_window_single_suffix(
            net,
            geom,
            &vcfg,
            extra_layers,
            sym_mode,
            Some(&variant.suffix),
            selector,
        );
        base_res.telemetry.total_solve_ms += vres.telemetry.total_solve_ms;
        base_res.telemetry.timers.t_op_extract_ms += vres.telemetry.timers.t_op_extract_ms;
        base_res.telemetry.timers.t_cnf_build_ms += vres.telemetry.timers.t_cnf_build_ms;
        base_res.telemetry.timers.t_cegar_verify_ms += vres.telemetry.timers.t_cegar_verify_ms;

        if vres.status == LnsStatus::Improved {
            let mut hit = vres;
            hit.knuth_orbit_attempted = attempted;
            hit.knuth_orbit_hit = true;
            hit.telemetry.total_solve_ms = base_res.telemetry.total_solve_ms;
            return hit;
        }
    }

    base_res.knuth_orbit_attempted = attempted;
    base_res
}

/// Runs Exact Window SAT-LNS substituting an explicit Knuth-transformed suffix `suffix_override`
/// (`S_π` with `π' == id`). Every accepted `Improved` hit passes both SWAR `2^N` and standalone
/// scalar `2^N` verification.
pub fn optimize_window_with_suffix_override(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
    self_dual: bool,
    suffix_override: &[Comparator],
    selector: &mut CegarSelector,
) -> LnsResult {
    let sym_mode = if self_dual {
        SymmetryMode::StrictSelfDual
    } else {
        SymmetryMode::None
    };
    let (mut res, _, _) = optimize_window_single_suffix(
        net,
        geom,
        cfg,
        extra_layers,
        sym_mode,
        Some(suffix_override),
        selector,
    );
    res.knuth_orbit_attempted = 1;
    if res.status == LnsStatus::Improved {
        res.knuth_orbit_hit = true;
    }
    res
}

fn optimize_window_single_suffix(
    net: &Network,
    geom: &WindowGeometry,
    cfg: &LnsConfig,
    extra_layers: usize,
    sym_mode: SymmetryMode,
    suffix_override: Option<&[Comparator]>,
    selector: &mut CegarSelector,
) -> (LnsResult, bool, Option<Vec<Comparator>>) {
    let start = Instant::now();
    let mut telemetry = SatTelemetry::default();
    let old_size = net.size();
    let old_depth = net.depth();
    let is_suffix_override = suffix_override.is_some();

    let t_op = Instant::now();
    let Some(mut win) = extract_window(net, geom, cfg, extra_layers, sym_mode) else {
        telemetry.timers.t_op_extract_ms += t_op.elapsed().as_secs_f64() * 1000.0;
        return (
            LnsResult {
                status: LnsStatus::Skipped,
                network: None,
                old_size,
                new_size: old_size,
                old_depth,
                new_depth: old_depth,
                window_k: 0,
                active_wires: 0,
                op_size: 0,
                failing_ps_count: 0,
                final_test_count: 0,
                knuth_orbit_attempted: 0,
                knuth_orbit_hit: false,
                telemetry,
            },
            false,
            None,
        );
    };

    if let Some(s_ov) = suffix_override {
        win.suffix = s_ov.to_vec();
        win.suffix_first_on_wire = compute_first_on_wire(win.n, &win.suffix);
    }

    if win.n > MAX_BITSET_N {
        telemetry.timers.t_op_extract_ms += t_op.elapsed().as_secs_f64() * 1000.0;
        return (
            LnsResult {
                status: LnsStatus::Skipped,
                network: None,
                old_size,
                new_size: old_size,
                old_depth,
                new_depth: old_depth,
                window_k: win.window_k,
                active_wires: win.active_wires.len(),
                op_size: 0,
                failing_ps_count: 0,
                final_test_count: 0,
                knuth_orbit_attempted: 0,
                knuth_orbit_hit: false,
                telemetry,
            },
            false,
            None,
        );
    }

    // Build suffix with fixed gates preserved (used for quick failing_ps seed check).
    let mut fixed_mid_and_suffix = Vec::new();
    for seg in &win.segments {
        match seg {
            MidSegment::FixedGate(c) => fixed_mid_and_suffix.push(*c),
            MidSegment::MutableLayers {
                fixed_after_layer, ..
            } => {
                for fl in fixed_after_layer {
                    fixed_mid_and_suffix.extend_from_slice(fl);
                }
            }
            MidSegment::MutableSlots { .. } => {}
        }
    }
    fixed_mid_and_suffix.extend_from_slice(&win.suffix);

    // Compute exact O(P), SWAR suffix-equivalence failing_ps, and SWAR dead-on-entry pairs.
    let (op_bitset_ref, op_unsorted, failing_ps) =
        selector.extract_op_and_failing_ps(win.n, &win.prefix, &fixed_mid_and_suffix);
    let op_size = op_bitset_ref.len();
    let entry = CegarSelector::analyze_entry_set_swar(op_bitset_ref, &win.active_wires);
    let pair_info = entry.pair_fires;
    let const_wires = entry.const_wires;
    // Soundness guard: skip redundant dual(v) injection ONLY when M' is self-dual AND
    // the entire fixed tail (fixed crossing gates + suffix S) is itself layer-by-layer self-dual.
    let fixed_suffix_is_self_dual =
        win.self_dual && is_slice_self_dual(win.n, &fixed_mid_and_suffix);
    let op_bitset_dual = (win.self_dual && !fixed_suffix_is_self_dual).then(|| op_bitset_ref.clone());
    // When `fixed_mid_and_suffix` is empty (tail window), every unsorted vector in O(P) fails.
    let failing_ps_count = if fixed_mid_and_suffix.is_empty() {
        op_unsorted.len()
    } else {
        failing_ps.len()
    };
    telemetry.timers.t_op_extract_ms += t_op.elapsed().as_secs_f64() * 1000.0;

    let require_scalar_verify = is_suffix_override
        || win.has_interleaved_fixed
        || matches!(cfg.mode, LnsMode::CompressDepth { .. });

    // Quick win: if `P o (fixed gates) o S` is already valid (all of M was redundant!), return immediately!
    // Skip shortcut when interleaved fixed gates sit between mutable layers (conservative soundness).
    let ps_already_valid = !win.has_interleaved_fixed
        && (op_unsorted.is_empty() || (!fixed_mid_and_suffix.is_empty() && failing_ps.is_empty()));
    if ps_already_valid && !matches!(cfg.mode, LnsMode::NeutralJump) {
        let t_ver = Instant::now();
        let mut full = win.prefix.clone();
        full.extend_from_slice(&fixed_mid_and_suffix);
        let ver = verify_exhaustive_swar_comparators(win.n, &full);
        if ver.valid {
            let (candidate, _pruned) = Network::new(win.n, full).prune_redundant();
            telemetry.timers.t_cegar_verify_ms += t_ver.elapsed().as_secs_f64() * 1000.0;
            let new_size = candidate.size();
            let new_depth = candidate.depth();
            let depth_ok = cfg.max_depth_limit.is_none_or(|dl| new_depth <= dl);
            let meets_goal = match cfg.mode {
                LnsMode::CompressDepth { target_delta, .. } => {
                    let max_allowed = ((old_size as isize) + target_delta).max(0) as usize;
                    (new_depth < old_depth && new_size <= max_allowed)
                        || (new_depth <= old_depth && new_size < old_size)
                }
                _ => new_size < old_size || (new_size == old_size && new_depth < old_depth),
            };
            if depth_ok && meets_goal {
                let scalar_ok = !is_suffix_override
                    && !matches!(cfg.mode, LnsMode::CompressDepth { .. })
                    || verify_exhaustive_scalar(candidate.n, &candidate.as_pairs()).is_ok();
                if scalar_ok {
                    return (
                        LnsResult {
                            status: LnsStatus::Improved,
                            network: Some(candidate),
                            old_size,
                            new_size,
                            old_depth,
                            new_depth,
                            window_k: win.window_k,
                            active_wires: win.active_wires.len(),
                            op_size,
                            failing_ps_count,
                            final_test_count: 0,
                            knuth_orbit_attempted: 0,
                            knuth_orbit_hit: false,
                            telemetry,
                        },
                        false,
                        None,
                    );
                }
            }
        } else {
            telemetry.timers.t_cegar_verify_ms += t_ver.elapsed().as_secs_f64() * 1000.0;
        }
    }

    let t_cnf0 = Instant::now();
    let mut solver_cfg = SolverConfig::default();
    solver_cfg.seed = cfg.seed;
    solver_cfg.enable_sym_break = false;
    solver_cfg.enable_xor = false;
    if cfg.solver_profile_id > 0 {
        solver_cfg = diversify_config(solver_cfg, cfg.solver_profile_id);
        solver_cfg.enable_sym_break = false;
        solver_cfg.enable_xor = false;
    }
    // Skip storing CSR clause mirror during pure 1T incremental solves (no portfolio escalation).
    let store_clauses = cfg.portfolio_threads > 1;
    let mut cnf = CnfBuilder::with_incremental_solver_opt(solver_cfg, store_clauses);

    let topo = build_window_topology(&mut cnf, &win, cfg, &pair_info, &const_wires);
    // Freeze topology literals so Gear-2 BVE never eliminates & restores them via recon_stack scans.
    topo.freeze_vars(&mut cnf);

    // Seed initial hard vectors: prioritize vectors in O(P) that `P o S` fails on!
    let mut tested_set: HashSet<u32> = HashSet::new();
    let seed_pool = if !failing_ps.is_empty() {
        &failing_ps
    } else {
        &op_unsorted
    };
    let initial_seeds = select_diverse_vectors(
        win.n,
        seed_pool,
        &tested_set,
        cfg.initial_seeds,
        Some(&fixed_mid_and_suffix),
        cfg.seed,
    );
    let use_monotone = cfg.use_monotone_encoding;
    for v in initial_seeds {
        if tested_set.insert(v) {
            encode_window_vector(&mut cnf, &topo, &win.suffix, v, use_monotone);
            if fixed_suffix_is_self_dual {
                // Logically covered by self-dual M' o S; mark covered without redundant clauses.
                tested_set.insert(dual_vector(win.n, v));
            }
        }
        if let Some(ref bs) = op_bitset_dual {
            let dv = dual_vector(win.n, v);
            if bs.contains(dv) && !is_sorted_bits(dv as u64, win.n) && tested_set.insert(dv) {
                encode_window_vector(&mut cnf, &topo, &win.suffix, dv, use_monotone);
            }
        }
    }
    telemetry.timers.t_cnf_build_ms += t_cnf0.elapsed().as_secs_f64() * 1000.0;

    let is_early_window = match geom {
        WindowGeometry::LayerSlice { start_layer, .. }
        | WindowGeometry::WireSubset { start_layer, .. } => *start_layer <= 2,
        WindowGeometry::ComparatorSlice { start, .. } => *start < win.n,
    };

    let mut final_status = LnsStatus::Timeout;
    let mut found_net: Option<Network> = None;
    let mut escalate_only = false;

    for round in 0..cfg.max_cegar_rounds {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if elapsed_ms >= cfg.window_timeout_ms as f64 {
            final_status = LnsStatus::Timeout;
            break;
        }
        // Two-tier adaptive stall cutoff: abort hopeless thrashing early/large windows fast
        // while preserving full budget for promising low-round mid/late windows.
        if cfg.adaptive_cutoff && round >= 1 {
            if (round >= 8 && cnf.num_clauses() >= 400_000 && failing_ps_count > 2_000)
                || (is_early_window && round >= 4 && elapsed_ms >= 1_500.0)
            {
                final_status = LnsStatus::Timeout;
                break;
            }
        }
        let rem_ms = (cfg.window_timeout_ms as f64 - elapsed_ms).max(1.0) as u64;
        telemetry.cegar_rounds = round + 1;

        let round_conflicts = cfg.max_round_conflicts.or_else(|| {
            cfg.adaptive_cutoff.then_some(if is_early_window {
                40_000
            } else {
                150_000
            })
        });

        let primary_assumps: [Lit; 1];
        let assumps_slice: &[Lit] = if let Some(ap) = topo.card_assump_primary {
            primary_assumps = [ap];
            &primary_assumps
        } else {
            &[]
        };

        let (status, model) = if !escalate_only {
            let budget = SolveBudget {
                timeout_ms: Some(cfg.round_timeout_ms.min(rem_ms)),
                max_conflicts: round_conflicts,
                ..SolveBudget::default()
            };
            let (st, m, stats, ms) = cnf
                .solve_incremental(assumps_slice, budget)
                .expect("live incremental solver attached");
            telemetry.record_solver_stats(&stats, ms, st);

            if st == SolveStatus::Interrupted && cfg.portfolio_threads > 1 {
                telemetry.escalated_to_portfolio = true;
                escalate_only = true;
                let p_budget = SolveBudget {
                    timeout_ms: Some(cfg.portfolio_timeout_ms.min(rem_ms)),
                    ..SolveBudget::default()
                };
                let (pst, pm, pstats, pinit_ms, psolve_ms) = cnf.solve_portfolio_timed(
                    cfg.portfolio_threads,
                    cfg.portfolio_pin,
                    cfg.use_sym_break,
                    cfg.seed.wrapping_add(round as u64),
                    p_budget,
                );
                telemetry.record_solver_stats_split(&pstats, pinit_ms, psolve_ms, pst);
                (pst, pm)
            } else {
                (st, m)
            }
        } else {
            let p_budget = SolveBudget {
                timeout_ms: Some(cfg.portfolio_timeout_ms.min(rem_ms)),
                ..SolveBudget::default()
            };
            let (pst, pm, pstats, pinit_ms, psolve_ms) = cnf.solve_portfolio_timed(
                cfg.portfolio_threads,
                cfg.portfolio_pin,
                cfg.use_sym_break,
                cfg.seed.wrapping_add(round as u64),
                p_budget,
            );
            telemetry.record_solver_stats_split(&pstats, pinit_ms, psolve_ms, pst);
            (pst, pm)
        };

        match status {
            SolveStatus::Unsat => {
                final_status = LnsStatus::Unsat;
                break;
            }
            SolveStatus::Interrupted => {
                final_status = LnsStatus::Timeout;
                break;
            }
            SolveStatus::Sat => {
                let t_ver = Instant::now();
                let m = model.expect("SAT must produce model");
                let mid = topo.decode(&m);
                let mut full = Vec::with_capacity(win.prefix.len() + mid.len() + win.suffix.len());
                full.extend_from_slice(&win.prefix);
                full.extend_from_slice(&mid);
                full.extend_from_slice(&win.suffix);

                // Exhaustive 2^N ground-truth verification!
                let ver = verify_exhaustive_swar_comparators(win.n, &full);
                if ver.valid {
                    let (candidate, _pruned) = Network::new(win.n, full).prune_redundant();
                    telemetry.timers.t_cegar_verify_ms += t_ver.elapsed().as_secs_f64() * 1000.0;
                    let new_size = candidate.size();
                    let new_depth = candidate.depth();
                    let depth_ok = cfg.max_depth_limit.is_none_or(|dl| new_depth <= dl);
                    if depth_ok {
                        match cfg.mode {
                            LnsMode::ReduceSize { .. } => {
                                if new_size < old_size {
                                    let scalar_ok = !require_scalar_verify
                                        || verify_exhaustive_scalar(
                                            candidate.n,
                                            &candidate.as_pairs(),
                                        )
                                        .is_ok();
                                    if scalar_ok {
                                        found_net = Some(candidate);
                                        final_status = LnsStatus::Improved;
                                        break;
                                    }
                                }
                            }
                            LnsMode::ReduceDepth { .. } => {
                                if new_depth < old_depth
                                    || (new_depth <= old_depth && new_size < old_size)
                                {
                                    let scalar_ok = !require_scalar_verify
                                        || verify_exhaustive_scalar(
                                            candidate.n,
                                            &candidate.as_pairs(),
                                        )
                                        .is_ok();
                                    if scalar_ok {
                                        found_net = Some(candidate);
                                        final_status = LnsStatus::Improved;
                                        break;
                                    }
                                }
                            }
                            LnsMode::CompressDepth { target_delta, .. } => {
                                let max_allowed =
                                    ((old_size as isize) + target_delta).max(0) as usize;
                                if (new_depth < old_depth && new_size <= max_allowed)
                                    || (new_depth <= old_depth && new_size < old_size)
                                {
                                    // Mandatory standalone scalar 2^N verification alongside SWAR!
                                    let pairs = candidate.as_pairs();
                                    if verify_exhaustive_scalar(candidate.n, &pairs).is_ok() {
                                        found_net = Some(candidate);
                                        final_status = LnsStatus::Improved;
                                        break;
                                    }
                                }
                            }
                            LnsMode::NeutralJump => {
                                if new_size < old_size {
                                    found_net = Some(candidate);
                                    final_status = LnsStatus::Improved;
                                    break;
                                }
                                if new_size == old_size
                                    && candidate.canonical_fingerprint()
                                        != net.canonical_fingerprint()
                                {
                                    found_net = Some(candidate);
                                    final_status = LnsStatus::Neutral;
                                    break;
                                }
                            }
                        }
                    }
                    // Candidate violated depth cap or was identical: block and continue.
                    let t_blk = Instant::now();
                    cnf.add_clause(&topo.blocking_clause(&m));
                    telemetry.timers.t_cnf_build_ms += t_blk.elapsed().as_secs_f64() * 1000.0;
                    continue;
                }

                // Collect diverse failing inputs x*, map through prefix P to get P(x*) in O(P)!
                let sample_cap = (cfg.batch_size * 8).max(128);
                let raw_fail = collect_failing_inputs_diverse(win.n, &full, sample_cap);
                telemetry.timers.t_cegar_verify_ms += t_ver.elapsed().as_secs_f64() * 1000.0;

                let t_cnf = Instant::now();
                let mut mid_plus_suffix = Vec::with_capacity(mid.len() + win.suffix.len());
                mid_plus_suffix.extend_from_slice(&mid);
                mid_plus_suffix.extend_from_slice(&win.suffix);

                let mut mapped_fail: Vec<u32> = Vec::with_capacity(raw_fail.len());
                for x in raw_fail {
                    let px = propagate_fixed_u32(&win.prefix, x);
                    if !tested_set.contains(&px) {
                        mapped_fail.push(px);
                    }
                }

                let batch = select_diverse_vectors(
                    win.n,
                    &mapped_fail,
                    &tested_set,
                    cfg.batch_size,
                    Some(&mid_plus_suffix),
                    cfg.seed.wrapping_add(round as u64 * 31),
                );
                if batch.is_empty() {
                    if let Some(x0) = ver.first_counterexample {
                        let px = propagate_fixed_u32(&win.prefix, x0);
                        if tested_set.insert(px) {
                            encode_window_vector(&mut cnf, &topo, &win.suffix, px, use_monotone);
                            if fixed_suffix_is_self_dual {
                                tested_set.insert(dual_vector(win.n, px));
                            }
                        } else {
                            // Unreachable for a sound encoding; prevent infinite loop.
                            cnf.add_clause(&topo.blocking_clause(&m));
                        }
                    }
                } else {
                    for px in batch {
                        if tested_set.insert(px) {
                            encode_window_vector(&mut cnf, &topo, &win.suffix, px, use_monotone);
                            if fixed_suffix_is_self_dual {
                                tested_set.insert(dual_vector(win.n, px));
                            }
                        }
                        if let Some(ref bs) = op_bitset_dual {
                            let dpx = dual_vector(win.n, px);
                            if bs.contains(dpx)
                                && !is_sorted_bits(dpx as u64, win.n)
                                && tested_set.insert(dpx)
                            {
                                encode_window_vector(&mut cnf, &topo, &win.suffix, dpx, use_monotone);
                            }
                        }
                    }
                }
                telemetry.timers.t_cnf_build_ms += t_cnf.elapsed().as_secs_f64() * 1000.0;
            }
        }
    }

    // Phase B: Warm assumption-based `reduce -> neutral` jump inside the SAME incremental solver!
    // Triggered only when Phase A closed UNSAT quickly AND the cardinality assumption caused UNSAT.
    let phase_a_unsat = final_status == LnsStatus::Unsat;
    if phase_a_unsat && topo.card_warm_neutral_armed {
        let gate_ms = cfg.warm_neutral_after_unsat_ms.unwrap_or(0);
        let elapsed_a = start.elapsed().as_secs_f64() * 1000.0;
        let assump_caused_unsat = topo
            .card_assump_primary
            .is_some_and(|ap| cnf.failed_assumptions().contains(&ap));
        let rem_total_ms = (cfg.window_timeout_ms as f64 - elapsed_a).max(0.0);
        if elapsed_a <= gate_ms as f64
            && assump_caused_unsat
            && cfg.warm_neutral_budget_ms > 0
            && rem_total_ms >= 25.0
        {
            let t_blk = Instant::now();
            add_original_window_blocking_clause(&mut cnf, &win, &topo.segments);
            telemetry.timers.t_cnf_build_ms += t_blk.elapsed().as_secs_f64() * 1000.0;

            let orig_dual_fp = net.dual_canonical_fingerprint();
            let phase_b_start = Instant::now();
            let phase_b_cap_ms = (cfg.warm_neutral_budget_ms as f64).min(rem_total_ms);
            let neutral_assumps: [Lit; 1];
            let b_slice: &[Lit] = if let Some(an) = topo.card_assump_neutral {
                neutral_assumps = [an];
                &neutral_assumps
            } else {
                &[]
            };

            for b_round in 0..12usize {
                let b_elapsed = phase_b_start.elapsed().as_secs_f64() * 1000.0;
                if b_elapsed >= phase_b_cap_ms {
                    break;
                }
                let b_rem = (phase_b_cap_ms - b_elapsed).max(1.0) as u64;
                let budget = SolveBudget {
                    timeout_ms: Some(b_rem),
                    max_conflicts: Some(30_000),
                    ..SolveBudget::default()
                };
                let (st, model, stats, ms) = cnf
                    .solve_incremental(b_slice, budget)
                    .expect("live incremental solver attached");
                telemetry.record_solver_stats(&stats, ms, st);
                match st {
                    SolveStatus::Unsat | SolveStatus::Interrupted => break,
                    SolveStatus::Sat => {
                        let t_ver = Instant::now();
                        let m = model.expect("SAT must produce model");
                        let mid = topo.decode(&m);
                        let mut full =
                            Vec::with_capacity(win.prefix.len() + mid.len() + win.suffix.len());
                        full.extend_from_slice(&win.prefix);
                        full.extend_from_slice(&mid);
                        full.extend_from_slice(&win.suffix);

                        let ver = verify_exhaustive_swar_comparators(win.n, &full);
                        if ver.valid {
                            let (candidate, _pruned) =
                                Network::new(win.n, full).prune_redundant();
                            telemetry.timers.t_cegar_verify_ms +=
                                t_ver.elapsed().as_secs_f64() * 1000.0;
                            let new_size = candidate.size();
                            let new_depth = candidate.depth();
                            let depth_ok = cfg.max_depth_limit.is_none_or(|dl| new_depth <= dl);
                            if depth_ok {
                                if new_size < old_size {
                                    found_net = Some(candidate);
                                    final_status = LnsStatus::Improved;
                                    break;
                                }
                                if new_size == old_size
                                    && candidate.dual_canonical_fingerprint() != orig_dual_fp
                                {
                                    found_net = Some(candidate);
                                    final_status = LnsStatus::Neutral;
                                    break;
                                }
                            }
                            cnf.add_clause(&topo.blocking_clause(&m));
                            continue;
                        }

                        // Refine CEGAR counterexamples inside the warm solver.
                        let sample_cap = (cfg.batch_size * 4).max(64);
                        let raw_fail = collect_failing_inputs_diverse(win.n, &full, sample_cap);
                        telemetry.timers.t_cegar_verify_ms +=
                            t_ver.elapsed().as_secs_f64() * 1000.0;

                        let t_cnf = Instant::now();
                        let mut mid_plus_suffix = Vec::with_capacity(mid.len() + win.suffix.len());
                        mid_plus_suffix.extend_from_slice(&mid);
                        mid_plus_suffix.extend_from_slice(&win.suffix);
                        let mut mapped_fail = Vec::with_capacity(raw_fail.len());
                        for x in raw_fail {
                            let px = propagate_fixed_u32(&win.prefix, x);
                            if !tested_set.contains(&px) {
                                mapped_fail.push(px);
                            }
                        }
                        let batch = select_diverse_vectors(
                            win.n,
                            &mapped_fail,
                            &tested_set,
                            cfg.batch_size,
                            Some(&mid_plus_suffix),
                            cfg.seed.wrapping_add(1000 + b_round as u64 * 37),
                        );
                        if batch.is_empty() {
                            if let Some(x0) = ver.first_counterexample {
                                let px = propagate_fixed_u32(&win.prefix, x0);
                                if tested_set.insert(px) {
                                    encode_window_vector(
                                        &mut cnf,
                                        &topo,
                                        &win.suffix,
                                        px,
                                        use_monotone,
                                    );
                                    if fixed_suffix_is_self_dual {
                                        tested_set.insert(dual_vector(win.n, px));
                                    }
                                } else {
                                    cnf.add_clause(&topo.blocking_clause(&m));
                                }
                            }
                        } else {
                            for px in batch {
                                if tested_set.insert(px) {
                                    encode_window_vector(
                                        &mut cnf,
                                        &topo,
                                        &win.suffix,
                                        px,
                                        use_monotone,
                                    );
                                    if fixed_suffix_is_self_dual {
                                        tested_set.insert(dual_vector(win.n, px));
                                    }
                                }
                                if let Some(ref bs) = op_bitset_dual {
                                    let dpx = dual_vector(win.n, px);
                                    if bs.contains(dpx)
                                        && !is_sorted_bits(dpx as u64, win.n)
                                        && tested_set.insert(dpx)
                                    {
                                        encode_window_vector(
                                            &mut cnf,
                                            &topo,
                                            &win.suffix,
                                            dpx,
                                            use_monotone,
                                        );
                                    }
                                }
                            }
                        }
                        telemetry.timers.t_cnf_build_ms += t_cnf.elapsed().as_secs_f64() * 1000.0;
                    }
                }
            }
        }
    }

    telemetry.vars = cnf.num_vars();
    telemetry.clauses = cnf.num_clauses();

    let (new_size, new_depth) = if let Some(ref cand) = found_net {
        (cand.size(), cand.depth())
    } else {
        (old_size, old_depth)
    };

    let orig_suffix_ret = (phase_a_unsat && !is_suffix_override && !win.suffix.is_empty())
        .then_some(win.suffix);

    (
        LnsResult {
            status: final_status,
            network: found_net,
            old_size,
            new_size,
            old_depth,
            new_depth,
            window_k: win.window_k,
            active_wires: win.active_wires.len(),
            op_size,
            failing_ps_count,
            final_test_count: tested_set.len(),
            knuth_orbit_attempted: 0,
            knuth_orbit_hit: false,
            telemetry,
        },
        phase_a_unsat,
        orig_suffix_ret,
    )
}

/// Generates overlapping comparator-slice windows with stride `len / 2` (min 1).
pub fn generate_comparator_windows(net: &Network, len: usize, stride: usize) -> Vec<WindowGeometry> {
    let total = net.size();
    if len == 0 || total == 0 {
        return Vec::new();
    }
    let step = stride.max(1);
    let mut windows = Vec::new();
    let mut start = 0usize;
    while start + len <= total {
        windows.push(WindowGeometry::ComparatorSlice { start, len });
        start += step;
    }
    if total > len && (start - step + len) < total {
        windows.push(WindowGeometry::ComparatorSlice {
            start: total - len,
            len,
        });
    }
    windows
}

/// Generates overlapping parallel layer-slice windows `[start_layer..start_layer+num_layers]`.
pub fn generate_layer_windows(net: &Network, num_layers: usize) -> Vec<WindowGeometry> {
    let depth = net.depth();
    if num_layers == 0 || depth == 0 {
        return Vec::new();
    }
    let mut windows = Vec::new();
    let mut start_layer = 0usize;
    while start_layer + num_layers <= depth {
        windows.push(WindowGeometry::LayerSlice {
            start_layer,
            num_layers,
        });
        start_layer += 1;
    }
    windows
}

/// Configuration for late-layer low-cut [`WindowGeometry::WireSubset`] cone windows (`P5b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LateConeConfig {
    /// Minimum start layer (HARD floor `>= 5` enforced at runtime; never generates `L0..5` cones).
    pub min_start_layer: usize,
    /// Minimum cone depth span (default `5`).
    pub min_span: usize,
    /// Maximum cone depth span (default `7`).
    pub max_span: usize,
    /// Minimum active wire count `|W|` inside the cone (default `8`).
    pub min_wires: usize,
    /// Maximum active wire count `|W|` inside the cone (default `12`).
    pub max_wires: usize,
    /// Maximum allowed crossing comparators touching exactly one wire in `W` (default `5`).
    pub max_crossings: usize,
    /// Minimum internal comparators (`i in W && j in W`) required to avoid trivial cones (default `10`).
    pub min_inside: usize,
    /// Maximum cones returned per network (budgeted sweep, default `4`).
    pub max_cones: usize,
}

impl Default for LateConeConfig {
    fn default() -> Self {
        Self {
            min_start_layer: 5,
            min_span: 5,
            max_span: 7,
            min_wires: 8,
            max_wires: 12,
            max_crossings: 5,
            min_inside: 10,
            max_cones: 4,
        }
    }
}

/// Counts `(inside, crossings)` comparators for a `WireSubset` cone on `[start_layer..end_layer)`.
pub fn count_wire_subset_crossings(
    net: &Network,
    start_layer: usize,
    end_layer: usize,
    wires: &[u8],
) -> (usize, usize) {
    let layers = compute_layers(net.n, &net.comparators);
    let sl = start_layer.min(layers.len());
    let el = end_layer.min(layers.len());
    let mut wmask = vec![false; net.n];
    for &w in wires {
        if (w as usize) < net.n {
            wmask[w as usize] = true;
        }
    }
    let mut inside = 0usize;
    let mut cross = 0usize;
    for layer in &layers[sl..el] {
        for &c in layer {
            let in_i = wmask[c.i as usize];
            let in_j = wmask[c.j as usize];
            if in_i && in_j {
                inside += 1;
            } else if in_i || in_j {
                cross += 1;
            }
        }
    }
    (inside, cross)
}

/// Generates budgeted late-layer (`start_layer >= 5` strictly enforced), low-crossing-count
/// (`cross <= cfg.max_crossings`) deep `5..7L` `WireSubset` cone windows using greedy min-cut
/// wire growth from each active wire seed.
pub fn generate_late_wire_cones(net: &Network, cfg: &LateConeConfig) -> Vec<WindowGeometry> {
    let n = net.n;
    let layers = compute_layers(n, &net.comparators);
    let depth = layers.len();
    let min_sl = cfg.min_start_layer.max(5);
    if min_sl >= depth || cfg.max_cones == 0 || cfg.min_wires > cfg.max_wires || cfg.min_wires < 2 {
        return Vec::new();
    }

    #[derive(Clone)]
    struct ConeCand {
        sl: usize,
        el: usize,
        wires: Vec<u8>,
        inside: usize,
        cross: usize,
    }

    let mut seen: HashSet<(usize, usize, Vec<u8>)> = HashSet::new();
    let mut cands: Vec<ConeCand> = Vec::new();

    for sl in min_sl..depth {
        let min_el = sl.saturating_add(cfg.min_span.max(1));
        let max_el = sl.saturating_add(cfg.max_span.max(cfg.min_span)).min(depth);
        if min_el > max_el {
            continue;
        }
        for el in min_el..=max_el {
            let mut adj = vec![vec![0usize; n]; n];
            let mut deg = vec![0usize; n];
            for layer in &layers[sl..el] {
                for &c in layer {
                    let a = c.i as usize;
                    let b = c.j as usize;
                    adj[a][b] += 1;
                    adj[b][a] += 1;
                    deg[a] += 1;
                    deg[b] += 1;
                }
            }
            let active: Vec<usize> = (0..n).filter(|&i| deg[i] > 0).collect();
            if active.len() < cfg.min_wires {
                continue;
            }
            let max_w = cfg.max_wires.min(active.len());

            for &seed in &active {
                let mut in_w = vec![false; n];
                in_w[seed] = true;
                let mut w_list = vec![seed];
                let mut inside_sum = 0usize;
                let mut cut_sum = deg[seed];

                while w_list.len() < max_w {
                    let mut best: Option<(isize, usize, usize, usize)> = None; // (gain, in_e, neg_v, v)
                    for &v in &active {
                        if in_w[v] {
                            continue;
                        }
                        let mut in_e = 0usize;
                        for &u in &w_list {
                            in_e += adj[v][u];
                        }
                        let out_e = deg[v] - in_e;
                        let gain = (in_e as isize) - (out_e as isize);
                        let key = (gain, in_e, n - v, v);
                        if best.is_none_or(|b| (key.0, key.1, key.2) > (b.0, b.1, b.2)) {
                            best = Some(key);
                        }
                    }
                    let Some((_, in_e, _, bv)) = best else {
                        break;
                    };
                    let out_e = deg[bv] - in_e;
                    in_w[bv] = true;
                    w_list.push(bv);
                    inside_sum += in_e;
                    cut_sum = cut_sum + out_e - in_e;

                    if w_list.len() >= cfg.min_wires
                        && cut_sum <= cfg.max_crossings
                        && inside_sum >= cfg.min_inside
                    {
                        let mut sorted_w: Vec<u8> = w_list.iter().map(|&x| x as u8).collect();
                        sorted_w.sort_unstable();
                        let dedup_key = (sl, el, sorted_w.clone());
                        if seen.insert(dedup_key) {
                            cands.push(ConeCand {
                                sl,
                                el,
                                wires: sorted_w,
                                inside: inside_sum,
                                cross: cut_sum,
                            });
                        }
                    }
                }
            }
        }
    }

    cands.sort_by(|a, b| {
        a.cross
            .cmp(&b.cross)
            .then_with(|| b.inside.cmp(&a.inside))
            .then_with(|| (b.el - b.sl).cmp(&(a.el - a.sl)))
            .then_with(|| b.wires.len().cmp(&a.wires.len()))
            .then_with(|| a.sl.cmp(&b.sl))
    });
    cands.truncate(cfg.max_cones);
    cands
        .into_iter()
        .map(|c| WindowGeometry::WireSubset {
            start_layer: c.sl,
            end_layer: c.el,
            wires: c.wires,
        })
        .collect()
}

/// Generates localized contiguous active-wire band windows `[lo..lo+band_wires]` over `[start_layer..end_layer]`.
pub fn generate_wire_subset_windows(
    net: &Network,
    band_wires: usize,
    layer_span: usize,
) -> Vec<WindowGeometry> {
    let n = net.n;
    let depth = net.depth();
    let bw = band_wires.min(n);
    if bw < 2 || layer_span == 0 || depth == 0 {
        return Vec::new();
    }
    let mut windows = Vec::new();
    let layer_step = (layer_span / 2).max(1);
    let wire_step = (bw / 2).max(1);

    let mut sl = 0usize;
    while sl < depth {
        let el = (sl + layer_span).min(depth);
        let mut lo = 0usize;
        while lo + bw <= n {
            let wires: Vec<u8> = (lo..(lo + bw)).map(|i| i as u8).collect();
            windows.push(WindowGeometry::WireSubset {
                start_layer: sl,
                end_layer: el,
                wires,
            });
            lo += wire_step;
        }
        if el == depth {
            break;
        }
        sl += layer_step;
    }
    windows
}

/// Convenience helper: sweeps a list of geometries over `net`, returning the first improvement
/// (or best neutral jump if `stop_on_neutral` is true) plus aggregate telemetry.
pub fn sweep_windows(
    net: &Network,
    windows: &[WindowGeometry],
    cfg: &LnsConfig,
) -> (LnsStatus, Option<Network>, Vec<LnsResult>) {
    let mut results = Vec::with_capacity(windows.len());
    for (idx, geom) in windows.iter().enumerate() {
        let mut wcfg = cfg.clone();
        wcfg.seed = cfg.seed.wrapping_add(idx as u64 * 0x9E37_79B9);
        let res = optimize_window(net, geom, &wcfg);
        let st = res.status;
        let improved_net = res.network.clone();
        results.push(res);
        if st == LnsStatus::Improved || st == LnsStatus::Neutral {
            return (st, improved_net, results);
        }
    }
    let any_timeout = results.iter().any(|r| r.status == LnsStatus::Timeout);
    let status = if any_timeout {
        LnsStatus::Timeout
    } else {
        LnsStatus::Unsat
    };
    (status, None, results)
}

/// Re-exports original window depth helper for callers inspecting `ExtractedWindow`.
pub fn window_orig_depth(n: usize, comps: &[Comparator]) -> usize {
    compute_depth(n, comps)
}

/// One scheduled SAT-LNS window item for [`run_lns_batch`].
#[derive(Clone, Debug)]
pub struct LnsWorkItem {
    pub orig_index: usize,
    pub geom: WindowGeometry,
    pub extra_layers: usize,
    pub self_dual: bool,
    pub seed: u64,
    /// Higher values execute earlier under LPT (Longest Processing Time first) scheduling.
    pub priority_hint: u64,
}

/// Deterministic LPT difficulty heuristic: earlier windows (larger `O(P)`) and wider spans
/// are scheduled first so fast late windows fill the tail and eliminate straggler barriers.
pub fn estimate_window_difficulty(net: &Network, geom: &WindowGeometry, extra_layers: usize) -> u64 {
    let depth = net.depth();
    let total = net.size();
    match geom {
        WindowGeometry::LayerSlice {
            start_layer,
            num_layers,
        } => {
            let earliness = depth.saturating_sub(*start_layer) as u64;
            let span = num_layers.saturating_add(extra_layers) as u64;
            earliness * 1024 + span * 64 + net.n as u64
        }
        WindowGeometry::ComparatorSlice { start, len } => {
            let earliness = total.saturating_sub(*start) as u64;
            earliness * 256 + (*len as u64) * 64 + net.n as u64
        }
        WindowGeometry::WireSubset {
            start_layer,
            end_layer,
            wires,
        } => {
            let earliness = depth.saturating_sub(*start_layer) as u64;
            let span = end_layer
                .saturating_sub(*start_layer)
                .saturating_add(extra_layers) as u64;
            earliness * 1024 + span * 64 + wires.len() as u64
        }
    }
}

/// Configuration for parallel LPT work-stealing SAT-LNS with optional Stage-2 portfolio escalation.
#[derive(Clone, Debug)]
pub struct LnsBatchConfig {
    pub sched: SchedMode,
    /// Number of Stage-1 concurrent 1T incremental workers (`0` = auto from `sched.sat_cpus`).
    pub sat_workers: usize,
    /// Per-window timeout for Stage-1 pure 1T incremental solve (`None` = `base_cfg.window_timeout_ms`).
    pub stage1_timeout_ms: Option<u64>,
    /// If true, windows timing out in Stage 1 escalate to a Stage-2 multi-thread portfolio solve.
    pub stage2_escalate: bool,
    /// Portfolio threads for Stage 2 (`0` = auto from `sched.sat_cpus`).
    pub stage2_threads: usize,
    /// Per-window timeout for Stage-2 portfolio solve (`None` = `base_cfg.window_timeout_ms`).
    pub stage2_timeout_ms: Option<u64>,
    /// Sort windows Longest-Processing-Time first (earliest/widest windows first).
    pub lpt_sort: bool,
    /// Stop stealing new Stage-1 items once any worker finds an `Improved` or `Neutral` network.
    pub stop_on_first_hit: bool,
    pub base_cfg: LnsConfig,
}

impl Default for LnsBatchConfig {
    fn default() -> Self {
        Self {
            sched: SchedMode::Flat16,
            sat_workers: 0,
            stage1_timeout_ms: None,
            stage2_escalate: true,
            stage2_threads: 0,
            stage2_timeout_ms: None,
            lpt_sort: true,
            stop_on_first_hit: false,
            base_cfg: LnsConfig::default(),
        }
    }
}

/// Result of a parallel LPT work-stealing SAT-LNS batch run.
#[derive(Clone, Debug)]
pub struct LnsBatchResult {
    /// Results aligned 1:1 with the input `items` order (`orig_index`).
    pub results: Vec<LnsResult>,
    pub wall_ms: f64,
    pub stage1_wall_ms: f64,
    pub stage2_wall_ms: f64,
    /// Sum of `(max_worker_finish_ms - worker_finish_ms)` across Stage-1 workers.
    pub barrier_idle_ms: f64,
    pub stage1_unsat: usize,
    pub stage1_timeouts: usize,
    pub stage2_attempted: usize,
    pub stage2_unsat: usize,
    pub stage2_improved: usize,
    pub sat_cpus_used: Vec<usize>,
}

fn skipped_result(net: &Network) -> LnsResult {
    LnsResult {
        status: LnsStatus::Skipped,
        network: None,
        old_size: net.size(),
        new_size: net.size(),
        old_depth: net.depth(),
        new_depth: net.depth(),
        window_k: 0,
        active_wires: 0,
        op_size: 0,
        failing_ps_count: 0,
        final_test_count: 0,
        knuth_orbit_attempted: 0,
        knuth_orbit_hit: false,
        telemetry: SatTelemetry::default(),
    }
}

/// Runs a batch of SAT-LNS windows using a wait-free global LPT work-stealing queue across
/// CCD-pinned 1T incremental workers (Stage 1), followed by optional multi-thread `PortfolioSolver`
/// escalation (Stage 2) strictly for Stage-1 timeouts.
pub fn run_lns_batch(
    net: &Network,
    items: &[LnsWorkItem],
    cfg: &LnsBatchConfig,
    external_stop: Option<Arc<AtomicBool>>,
) -> LnsBatchResult {
    let t_all = Instant::now();
    let topo = CpuTopology::detect();
    let sat_cpus = cfg.sched.sat_cpus(&topo);
    let n_items = items.len();
    if n_items == 0 {
        return LnsBatchResult {
            results: Vec::new(),
            wall_ms: 0.0,
            stage1_wall_ms: 0.0,
            stage2_wall_ms: 0.0,
            barrier_idle_ms: 0.0,
            stage1_unsat: 0,
            stage1_timeouts: 0,
            stage2_attempted: 0,
            stage2_unsat: 0,
            stage2_improved: 0,
            sat_cpus_used: sat_cpus,
        };
    }

    let max_avail = sat_cpus.len().max(1);
    let n_workers = if cfg.sat_workers == 0 {
        max_avail.min(n_items)
    } else {
        cfg.sat_workers.max(1).min(n_items)
    };
    let s1_timeout_ms = cfg.stage1_timeout_ms.unwrap_or(cfg.base_cfg.window_timeout_ms);
    let s2_timeout_ms = cfg.stage2_timeout_ms.unwrap_or(cfg.base_cfg.window_timeout_ms);
    let s2_threads = if cfg.stage2_threads == 0 {
        max_avail
    } else {
        cfg.stage2_threads.max(1)
    };

    // Build LPT execution order without mutating input ordering.
    let mut order: Vec<usize> = (0..n_items).collect();
    if cfg.lpt_sort {
        order.sort_by(|&a, &b| {
            items[b]
                .priority_hint
                .cmp(&items[a].priority_hint)
                .then_with(|| items[a].orig_index.cmp(&items[b].orig_index))
        });
    }

    let slots: Vec<Mutex<Option<LnsResult>>> = (0..n_items).map(|_| Mutex::new(None)).collect();
    let worker_finish: Vec<Mutex<f64>> = (0..n_workers).map(|_| Mutex::new(0.0)).collect();
    let next_pos = AtomicUsize::new(0);
    let local_stop = AtomicBool::new(false);

    // Stage 1: wait-free global work-stealing across pinned 1T incremental workers.
    let t_s1 = Instant::now();
    std::thread::scope(|scope| {
        for tid in 0..n_workers {
            let cpu = if !sat_cpus.is_empty() {
                Some(sat_cpus[tid % sat_cpus.len()])
            } else {
                None
            };
            let order_ref = &order;
            let slots_ref = &slots;
            let finish_ref = &worker_finish;
            let next_ref = &next_pos;
            let stop_ref = &local_stop;
            let ext_stop_ref = external_stop.as_deref();
            let base_cfg = &cfg.base_cfg;
            let stop_on_hit = cfg.stop_on_first_hit;

            scope.spawn(move || {
                if let Some(c) = cpu {
                    pin_current_thread_to_cpu(c);
                }
                let mut selector = CegarSelector::new();
                loop {
                    if stop_ref.load(Ordering::Relaxed)
                        || ext_stop_ref.is_some_and(|f| f.load(Ordering::Relaxed))
                    {
                        break;
                    }
                    let pos = next_ref.fetch_add(1, Ordering::Relaxed);
                    if pos >= order_ref.len() {
                        break;
                    }
                    let idx = order_ref[pos];
                    let item = &items[idx];
                    let mut wcfg = base_cfg.clone();
                    wcfg.seed = item.seed;
                    wcfg.solver_profile_id = tid;
                    wcfg.portfolio_threads = 1;
                    wcfg.portfolio_pin = PinMode::Off;
                    wcfg.window_timeout_ms = s1_timeout_ms;
                    wcfg.round_timeout_ms = s1_timeout_ms;
                    wcfg.portfolio_timeout_ms = s1_timeout_ms;

                    let res = optimize_window_with_selector(
                        net,
                        &item.geom,
                        &wcfg,
                        item.extra_layers,
                        item.self_dual,
                        &mut selector,
                    );
                    let is_hit = matches!(res.status, LnsStatus::Improved | LnsStatus::Neutral);
                    *slots_ref[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
                    if stop_on_hit && is_hit {
                        stop_ref.store(true, Ordering::Release);
                    }
                }
                let fin_ms = t_s1.elapsed().as_secs_f64() * 1000.0;
                *finish_ref[tid].lock().unwrap_or_else(|e| e.into_inner()) = fin_ms;
            });
        }
    });
    let stage1_wall_ms = t_s1.elapsed().as_secs_f64() * 1000.0;

    let mut max_fin = 0.0f64;
    let mut fin_times = Vec::with_capacity(n_workers);
    for m in &worker_finish {
        let f = *m.lock().unwrap_or_else(|e| e.into_inner());
        if f > max_fin {
            max_fin = f;
        }
        fin_times.push(f);
    }
    let barrier_idle_ms: f64 = fin_times.iter().map(|&f| (max_fin - f).max(0.0)).sum();

    let mut results: Vec<LnsResult> = Vec::with_capacity(n_items);
    let mut stage1_unsat = 0usize;
    let mut stage1_timeouts = 0usize;
    let mut to_escalate: Vec<usize> = Vec::new();
    for (idx, m) in slots.into_iter().enumerate() {
        let res = m
            .into_inner()
            .unwrap_or_else(|e| e.into_inner())
            .unwrap_or_else(|| skipped_result(net));
        match res.status {
            LnsStatus::Unsat => stage1_unsat += 1,
            LnsStatus::Timeout => {
                stage1_timeouts += 1;
                to_escalate.push(idx);
            }
            _ => {}
        }
        results.push(res);
    }

    // Stage 2: escalate strictly the Stage-1 timeout windows to a multi-thread portfolio.
    let mut stage2_attempted = 0usize;
    let mut stage2_unsat = 0usize;
    let mut stage2_improved = 0usize;
    let stage2_wall_ms = if cfg.stage2_escalate
        && s2_threads > 1
        && !to_escalate.is_empty()
        && !local_stop.load(Ordering::Relaxed)
        && !external_stop.as_ref().is_some_and(|f| f.load(Ordering::Relaxed))
    {
        let t_s2 = Instant::now();
        let pin = cfg.sched.portfolio_pin();
        let _aff_guard = if matches!(cfg.sched, SchedMode::Ccd1_8t) && !sat_cpus.is_empty() {
            Some(ScopedAffinity::new(&sat_cpus))
        } else {
            None
        };
        for idx in to_escalate {
            if external_stop.as_ref().is_some_and(|f| f.load(Ordering::Relaxed)) {
                break;
            }
            let item = &items[idx];
            let mut wcfg = cfg.base_cfg.clone();
            wcfg.seed = item.seed.wrapping_add(0x52_54_0001);
            wcfg.portfolio_threads = s2_threads;
            wcfg.portfolio_pin = pin;
            wcfg.window_timeout_ms = s2_timeout_ms;
            wcfg.portfolio_timeout_ms = s2_timeout_ms;
            // Enter portfolio escalation quickly since Stage 1 already proved 1T timed out.
            wcfg.round_timeout_ms = cfg.base_cfg.round_timeout_ms.min(s2_timeout_ms.max(1));

            let mut s2_res = optimize_window_with_options(
                net,
                &item.geom,
                &wcfg,
                item.extra_layers,
                item.self_dual,
            );
            stage2_attempted += 1;
            if s2_res.status == LnsStatus::Unsat {
                stage2_unsat += 1;
            } else if matches!(s2_res.status, LnsStatus::Improved | LnsStatus::Neutral) {
                stage2_improved += 1;
            }
            s2_res.telemetry.escalated_to_portfolio = true;
            results[idx] = s2_res;
            if cfg.stop_on_first_hit
                && matches!(results[idx].status, LnsStatus::Improved | LnsStatus::Neutral)
            {
                break;
            }
        }
        t_s2.elapsed().as_secs_f64() * 1000.0
    } else {
        0.0
    };

    LnsBatchResult {
        results,
        wall_ms: t_all.elapsed().as_secs_f64() * 1000.0,
        stage1_wall_ms,
        stage2_wall_ms,
        barrier_idle_ms,
        stage1_unsat,
        stage1_timeouts,
        stage2_attempted,
        stage2_unsat,
        stage2_improved,
        sat_cpus_used: sat_cpus,
    }
}
