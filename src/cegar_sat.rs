//! Prefix-guided exact depth & size CEGAR sorting network synthesis engine.
//!
//! Uses `nodus` (1T incremental -> multi-thread `PortfolioSolver` escalation)
//! with optional Sinz size caps, Parberry / Green canonical prefixes,
//! Codish-et-al. End-Game last-layer constraints, dual-reversal symmetry,
//! and certified UNSAT emission verified via `$HOME/bin/lrat-check`.

use std::collections::HashSet;
use std::path::PathBuf;
use std::time::Instant;

use nodus::{Lit, PinMode, SolveBudget, SolveStatus, SolverConfig};

use crate::cegar_select::CegarSelector;
use crate::network::{Comparator, MAX_BITSET_N, Network, is_sorted_bits};
use crate::sat_common::{
    CnfBuilder, SatTelemetry, Signal, certify_unsat_cnf, dual_vector, encode_at_most_k_sinz,
    encode_comparator_guarded_signal, encode_exactly_one, encode_passthrough_guarded_signal,
    generate_seed_vectors, is_slice_self_dual, select_diverse_vectors,
};
use crate::verifier::{collect_failing_inputs_diverse, verify_exhaustive_swar_comparators};

/// Canonical prefix choice for exact synthesis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrefixKind {
    /// No fixed prefix.
    None,
    /// Parberry maximal first layer: `(0,1), (2,3), ...`
    FirstLayerMaximal,
    /// Two-layer Green-style prefix: maximal layer 1 + 4-wire pairing `(0,2),(1,3),...` in layer 2.
    GreenTwoLayer,
    /// User-provided fixed prefix (in topological order).
    Custom(Vec<Comparator>),
}

/// Configuration for [`synthesize_cegar`].
#[derive(Clone, Debug)]
pub struct CegarConfig {
    pub n: usize,
    pub target_depth: usize,
    /// Optional upper bound on total comparator count (INCLUDING fixed prefix).
    pub max_size: Option<usize>,
    pub prefix: PrefixKind,
    /// Restrict the final layer to adjacent comparators `(i, i+1)` only (Codish et al. End Game).
    pub endgame_adjacent_only: bool,
    /// Forbid two consecutive unused wires in the final layer.
    /// Automatically ignored if `max_size` is `Some(_)` so size optimality is never broken.
    pub endgame_no_adjacent_idle: bool,
    /// Enforce dual-reversal symmetry `(i, j) <-> (n-1-j, n-1-i)` (only valid when `n` is even).
    pub dual_symmetric: bool,
    /// ASAP-push canonicalization: `(u[l][i] && u[l][j]) => !g[l+1][i][j]`.
    pub use_asap_push: bool,
    /// Initial number of diverse 0-1 seed vectors.
    pub initial_seeds: usize,
    /// Maximum diverse counterexamples injected per CEGAR round.
    pub batch_size: usize,
    pub max_cegar_rounds: usize,
    /// Per-round timeout for 1T incremental solver before escalating to `PortfolioSolver`.
    pub round_timeout_ms: u64,
    pub portfolio_threads: usize,
    pub portfolio_pin: PinMode,
    pub portfolio_timeout_ms: u64,
    pub total_timeout_ms: u64,
    /// Enable `nodus` static symmetry breaking when escalating to `PortfolioSolver`.
    pub use_sym_break: bool,
    /// If `Some(dir)`, re-solve any proven UNSAT formula with `PROOF == true` and verify via `lrat-check`.
    pub certify_unsat_dir: Option<PathBuf>,
    pub certify_tag: String,
    pub seed: u64,
}

impl CegarConfig {
    pub fn new(n: usize, target_depth: usize) -> Self {
        Self {
            n,
            target_depth,
            max_size: None,
            prefix: PrefixKind::FirstLayerMaximal,
            endgame_adjacent_only: true,
            endgame_no_adjacent_idle: false,
            dual_symmetric: false,
            use_asap_push: true,
            initial_seeds: 32,
            batch_size: 24,
            max_cegar_rounds: 64,
            round_timeout_ms: 8_000,
            portfolio_threads: 16,
            portfolio_pin: PinMode::Off,
            portfolio_timeout_ms: 60_000,
            total_timeout_ms: 300_000,
            use_sym_break: true,
            certify_unsat_dir: None,
            certify_tag: format!("cegar_n{n}_d{target_depth}"),
            seed: 0xC0DE_5EED_1234_5678,
        }
    }
}

/// Final outcome status of [`synthesize_cegar`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CegarStatus {
    Sat,
    Unsat,
    Timeout,
}

/// Output of [`synthesize_cegar`].
#[derive(Clone, Debug)]
pub struct CegarResult {
    pub status: CegarStatus,
    pub network: Option<Network>,
    pub lrat_verified: bool,
    pub cnf_path: Option<PathBuf>,
    pub lrat_path: Option<PathBuf>,
    pub final_test_count: usize,
    pub telemetry: SatTelemetry,
}

/// Builds the comparator list for a canonical [`PrefixKind`].
pub fn build_prefix(n: usize, kind: &PrefixKind) -> Vec<Comparator> {
    match kind {
        PrefixKind::None => Vec::new(),
        PrefixKind::FirstLayerMaximal => {
            let mut comps = Vec::with_capacity(n / 2);
            let mut i = 0;
            while i + 1 < n {
                comps.push(Comparator::new(i as u8, (i + 1) as u8));
                i += 2;
            }
            comps
        }
        PrefixKind::GreenTwoLayer => {
            let mut comps = build_prefix(n, &PrefixKind::FirstLayerMaximal);
            // Pair adjacent blocks of 4: (0,2),(1,3), (4,6),(5,7), ...
            let mut b = 0;
            while b + 3 < n {
                comps.push(Comparator::new(b as u8, (b + 2) as u8));
                comps.push(Comparator::new((b + 1) as u8, (b + 3) as u8));
                b += 4;
            }
            // Handle remainder of 2 or 3 wires cleanly.
            if b + 2 < n {
                comps.push(Comparator::new(b as u8, (b + 2) as u8));
            }
            comps
        }
        PrefixKind::Custom(comps) => comps.clone(),
    }
}

struct LayerTopology {
    n: usize,
    num_layers: usize,
    /// `g[l][i][j]` for `0 <= i < j < n`; `None` if forbidden/eliminated.
    g: Vec<Vec<Vec<Option<Lit>>>>,
    /// `u[l][i]` = wire `i` unused in layer `l`.
    u: Vec<Vec<Lit>>,
    /// Distinct non-duplicate wire-pair literals (one per symmetric orbit when `dual_symmetric`).
    #[allow(dead_code)]
    all_gate_lits: Vec<Lit>,
}

impl LayerTopology {
    fn decode(&self, model: &[bool]) -> Vec<Comparator> {
        let mut out = Vec::new();
        for l in 0..self.num_layers {
            for i in 0..self.n {
                for j in (i + 1)..self.n {
                    if let Some(lit) = self.g[l][i][j]
                        && model[lit.var_idx()]
                    {
                        out.push(Comparator::new(i as u8, j as u8));
                    }
                }
            }
        }
        out
    }

    fn blocking_clause(&self, model: &[bool]) -> Vec<Lit> {
        let mut cl = Vec::new();
        for l in 0..self.num_layers {
            for i in 0..self.n {
                for j in (i + 1)..self.n {
                    if let Some(lit) = self.g[l][i][j] {
                        if model[lit.var_idx()] {
                            cl.push(!lit);
                        } else {
                            cl.push(lit);
                        }
                    }
                }
            }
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
        for row in &self.u {
            for &lit in row {
                cnf.freeze_var_unchecked(lit);
            }
        }
    }
}

#[inline]
fn mirror_pair(n: usize, i: usize, j: usize) -> (usize, usize) {
    (n - 1 - j, n - 1 - i)
}

/// Computes which pairs `(i, j)` can actually swap (`v[i]==1 && v[j]==0`) for at least one `v in op`.
fn compute_firing_pairs(n: usize, op: &[u32]) -> Vec<Vec<bool>> {
    let mut fires = vec![vec![false; n]; n];
    for &v in op {
        for i in 0..n {
            if ((v >> i) & 1) == 0 {
                continue;
            }
            for j in (i + 1)..n {
                if ((v >> j) & 1) == 0 {
                    fires[i][j] = true;
                }
            }
        }
    }
    fires
}

fn build_topology(
    cnf: &mut CnfBuilder,
    cfg: &CegarConfig,
    prefix: &[Comparator],
    prefix_depth: usize,
    op_vectors: &[u32],
) -> Result<LayerTopology, CegarStatus> {
    let n = cfg.n;
    if prefix_depth > cfg.target_depth {
        return Err(CegarStatus::Unsat);
    }
    let num_layers = cfg.target_depth - prefix_depth;
    let remaining_size = cfg.max_size.map(|ms| ms.checked_sub(prefix.len()));
    if let Some(None) = remaining_size {
        return Err(CegarStatus::Unsat);
    }
    let rem_cap = remaining_size.flatten();

    let use_sym = cfg.dual_symmetric && n.is_multiple_of(2);
    let fires_l0 = if !op_vectors.is_empty() {
        Some(compute_firing_pairs(n, op_vectors))
    } else {
        None
    };

    let mut g: Vec<Vec<Vec<Option<Lit>>>> = vec![vec![vec![None; n]; n]; num_layers];
    let mut u: Vec<Vec<Lit>> = Vec::with_capacity(num_layers);
    let mut all_gate_lits: Vec<Lit> = Vec::new();
    let mut active_u_lits: Vec<Lit> = Vec::new();

    for l in 0..num_layers {
        let is_last = l + 1 == num_layers;
        let adjacent_only = is_last && cfg.endgame_adjacent_only;

        let mut u_layer = Vec::with_capacity(n);
        for i in 0..n {
            let ui = if use_sym && i >= n / 2 {
                u_layer[n - 1 - i]
            } else {
                let lit = cnf.new_var();
                active_u_lits.push(!lit);
                lit
            };
            u_layer.push(ui);
        }
        u.push(u_layer);

        for i in 0..n {
            for j in (i + 1)..n {
                if adjacent_only && j != i + 1 {
                    continue;
                }
                if use_sym {
                    let (mi, mj) = mirror_pair(n, i, j);
                    if (mi, mj) < (i, j) {
                        // Always mirror canonical decision so both endpoints stay consistent.
                        g[l][i][j] = g[l][mi][mj];
                        continue;
                    }
                    if l == 0
                        && let Some(ref f0) = fires_l0
                        && !f0[i][j]
                        && !f0[mi][mj]
                    {
                        continue;
                    }
                    let lit = cnf.new_var();
                    g[l][i][j] = Some(lit);
                    all_gate_lits.push(lit);
                } else {
                    if l == 0
                        && let Some(ref f0) = fires_l0
                        && !f0[i][j]
                    {
                        continue;
                    }
                    let lit = cnf.new_var();
                    g[l][i][j] = Some(lit);
                    all_gate_lits.push(lit);
                }
            }
        }

        // Exactly-one per wire in layer l (only first half needed under dual symmetry).
        let wire_limit = if use_sym { n / 2 } else { n };
        for i in 0..wire_limit {
            let mut lits = Vec::with_capacity(n);
            lits.push(u[l][i]);
            for a in 0..i {
                if let Some(gl) = g[l][a][i] {
                    lits.push(gl);
                }
            }
            for b in (i + 1)..n {
                if let Some(gl) = g[l][i][b] {
                    lits.push(gl);
                }
            }
            encode_exactly_one(cnf, &lits);
        }

        // Last-layer End-Game maximality (safe only when size is unconstrained!).
        if is_last && cfg.endgame_no_adjacent_idle && cfg.max_size.is_none() {
            for i in 0..(n - 1) {
                cnf.add_binary(!u[l][i], !u[l][i + 1]);
            }
        }
    }

    // Consecutive duplicate prohibition & ASAP-push canonicalization.
    for l in 0..num_layers.saturating_sub(1) {
        for i in 0..n {
            for j in (i + 1)..n {
                let (Some(g_curr), Some(g_next)) = (g[l][i][j], g[l + 1][i][j]) else {
                    continue;
                };
                if g_curr != g_next {
                    cnf.add_binary(!g_curr, !g_next);
                } else {
                    cnf.add_unit(!g_curr);
                }
                if cfg.use_asap_push {
                    // (u[l][i] && u[l][j]) => !g[l+1][i][j]
                    cnf.add_ternary(!u[l][i], !u[l][j], !g_next);
                }
            }
        }
    }

    // Also forbid duplicating the last comparator of prefix on wires untouched afterward.
    if num_layers > 0 && !prefix.is_empty() {
        let mut last_on_wire: Vec<Option<Comparator>> = vec![None; n];
        for &c in prefix {
            last_on_wire[c.i as usize] = Some(c);
            last_on_wire[c.j as usize] = Some(c);
        }
        for i in 0..n {
            for j in (i + 1)..n {
                if let Some(gl0) = g[0][i][j]
                    && last_on_wire[i] == Some(Comparator::new(i as u8, j as u8))
                    && last_on_wire[j] == Some(Comparator::new(i as u8, j as u8))
                {
                    cnf.add_unit(!gl0);
                }
            }
        }
    }

    // Exact compact size cap via active-wire literals (!u):
    // - Standard mode: sum(!u) == 2 * (#gates) <= 2 * cap.
    // - Self-dual even-N mode: sum(!u_orbit) == #gates <= cap (19x fewer Sinz vars!).
    if let Some(cap) = rem_cap {
        let bound = if use_sym { cap } else { cap.saturating_mul(2) };
        encode_at_most_k_sinz(cnf, &active_u_lits, bound);
    }

    Ok(LayerTopology {
        n,
        num_layers,
        g,
        u,
        all_gate_lits,
    })
}

fn encode_test_vector(cnf: &mut CnfBuilder, topo: &LayerTopology, x: u32) {
    let n = topo.n;
    debug_assert!(n <= 32, "encode_test_vector stack buffer supports n <= 32");
    let weight = x.count_ones() as usize;
    let zeros = n - weight;

    let mut curr = [Signal::Const(false); 32];
    for (i, slot) in curr[..n].iter_mut().enumerate() {
        *slot = Signal::Const(((x >> i) & 1) != 0);
    }

    for l in 0..topo.num_layers {
        let is_last = l + 1 == topo.num_layers;
        let mut next = [Signal::Const(false); 32];
        for (i, slot) in next[..n].iter_mut().enumerate() {
            *slot = if is_last {
                Signal::Const(i >= zeros)
            } else {
                Signal::Var(cnf.new_var())
            };
        }

        for i in 0..n {
            // Passthrough if unused.
            match next[i] {
                Signal::Var(out_i) => {
                    encode_passthrough_guarded_signal(cnf, topo.u[l][i], curr[i], out_i);
                }
                Signal::Const(target) => {
                    match curr[i] {
                        Signal::Const(c) => {
                            if c != target {
                                cnf.add_unit(!topo.u[l][i]);
                            }
                        }
                        Signal::Var(in_i) => {
                            cnf.add_binary(!topo.u[l][i], if target { in_i } else { !in_i });
                        }
                    }
                }
            }
        }

        for i in 0..n {
            for j in (i + 1)..n {
                let Some(gl) = topo.g[l][i][j] else { continue };
                match (next[i], next[j]) {
                    (Signal::Var(oi), Signal::Var(oj)) => {
                        encode_comparator_guarded_signal(cnf, gl, curr[i], curr[j], oi, oj);
                    }
                    (Signal::Const(ti), Signal::Const(tj)) => {
                        // Force min(curr[i], curr[j]) == ti and max(curr[i], curr[j]) == tj.
                        encode_min_max_const(cnf, gl, curr[i], curr[j], ti, tj);
                    }
                    _ => unreachable!("all wires in a layer share Var vs Const"),
                }
            }
        }

        curr = next;
    }

    // Special case: 0 remaining layers means prefix alone must sort x.
    if topo.num_layers == 0 && !is_sorted_bits(x as u64, n) {
        cnf.add_clause(&[]);
    }
}

#[inline]
fn encode_min_max_const(
    cnf: &mut CnfBuilder,
    g: Lit,
    a: Signal,
    b: Signal,
    target_lo: bool,
    target_hi: bool,
) {
    let ng = !g;
    // min(a, b) == target_lo
    match (target_lo, a, b) {
        (true, Signal::Var(va), Signal::Var(vb)) => {
            cnf.add_binary(ng, va);
            cnf.add_binary(ng, vb);
        }
        (false, Signal::Var(va), Signal::Var(vb)) => {
            cnf.add_ternary(ng, !va, !vb);
        }
        (true, Signal::Const(false), _) | (true, _, Signal::Const(false)) => {
            cnf.add_unit(ng);
            return;
        }
        (true, Signal::Const(true), Signal::Var(v))
        | (true, Signal::Var(v), Signal::Const(true)) => {
            cnf.add_binary(ng, v);
        }
        (true, Signal::Const(true), Signal::Const(true)) => {}
        (false, Signal::Const(true), Signal::Const(true)) => {
            cnf.add_unit(ng);
            return;
        }
        (false, Signal::Const(true), Signal::Var(v))
        | (false, Signal::Var(v), Signal::Const(true)) => {
            cnf.add_binary(ng, !v);
        }
        (false, Signal::Const(false), _) | (false, _, Signal::Const(false)) => {}
    }

    // max(a, b) == target_hi
    match (target_hi, a, b) {
        (false, Signal::Var(va), Signal::Var(vb)) => {
            cnf.add_binary(ng, !va);
            cnf.add_binary(ng, !vb);
        }
        (true, Signal::Var(va), Signal::Var(vb)) => {
            cnf.add_ternary(ng, va, vb);
        }
        (false, Signal::Const(true), _) | (false, _, Signal::Const(true)) => {
            cnf.add_unit(ng);
        }
        (false, Signal::Const(false), Signal::Var(v))
        | (false, Signal::Var(v), Signal::Const(false)) => {
            cnf.add_binary(ng, !v);
        }
        (false, Signal::Const(false), Signal::Const(false)) => {}
        (true, Signal::Const(false), Signal::Const(false)) => {
            cnf.add_unit(ng);
        }
        (true, Signal::Const(false), Signal::Var(v))
        | (true, Signal::Var(v), Signal::Const(false)) => {
            cnf.add_binary(ng, v);
        }
        (true, Signal::Const(true), _) | (true, _, Signal::Const(true)) => {}
    }
}

/// Runs prefix-guided exact depth/size CEGAR synthesis via `nodus`.
pub fn synthesize_cegar(cfg: &CegarConfig) -> CegarResult {
    let start = Instant::now();
    let mut telemetry = SatTelemetry::default();

    let n = cfg.n;
    let prefix = build_prefix(n, &cfg.prefix);
    let prefix_depth = crate::network::compute_depth(n, &prefix);

    if n <= 1 {
        let net = Network::new(n, Vec::new());
        return CegarResult {
            status: CegarStatus::Sat,
            network: Some(net),
            lrat_verified: false,
            cnf_path: None,
            lrat_path: None,
            final_test_count: 0,
            telemetry,
        };
    }

    // Handle trivial 0-remaining-layer case directly.
    if prefix_depth == cfg.target_depth {
        let ver = verify_exhaustive_swar_comparators(n, &prefix);
        if ver.valid && cfg.max_size.is_none_or(|ms| prefix.len() <= ms) {
            return CegarResult {
                status: CegarStatus::Sat,
                network: Some(Network::new(n, prefix)),
                lrat_verified: false,
                cnf_path: None,
                lrat_path: None,
                final_test_count: 0,
                telemetry,
            };
        }
        return CegarResult {
            status: CegarStatus::Unsat,
            network: None,
            lrat_verified: false,
            cnf_path: None,
            lrat_path: None,
            final_test_count: 0,
            telemetry,
        };
    }

    // Exact O(P) only when n fits comfortably in OutputBitset.
    let mut selector = CegarSelector::new();
    let t_op = Instant::now();
    let op_unsorted: Vec<u32> = if n <= 18 && n <= MAX_BITSET_N {
        let (_bs, unsorted, _fps) = selector.extract_op_and_failing_ps(n, &prefix, &[]);
        unsorted
    } else {
        Vec::new()
    };
    telemetry.timers.t_op_extract_ms += t_op.elapsed().as_secs_f64() * 1000.0;

    let t_cnf0 = Instant::now();
    let mut solver_cfg = SolverConfig::default();
    solver_cfg.seed = cfg.seed;
    solver_cfg.enable_sym_break = false;
    solver_cfg.enable_xor = false;
    let store_clauses = cfg.portfolio_threads > 1 || cfg.certify_unsat_dir.is_some();
    let mut cnf = CnfBuilder::with_incremental_solver_opt(solver_cfg, store_clauses);

    let topo = match build_topology(&mut cnf, cfg, &prefix, prefix_depth, &op_unsorted) {
        Ok(t) => t,
        Err(st) => {
            telemetry.timers.t_cnf_build_ms += t_cnf0.elapsed().as_secs_f64() * 1000.0;
            return CegarResult {
                status: st,
                network: None,
                lrat_verified: false,
                cnf_path: None,
                lrat_path: None,
                final_test_count: 0,
                telemetry,
            };
        }
    };
    topo.freeze_vars(&mut cnf);

    // Seed initial hard test vectors (also inject dual complement-reversal if self-dual).
    let prefix_is_sym = cfg.dual_symmetric && n.is_multiple_of(2) && is_slice_self_dual(n, &prefix);
    let mut tested_set: HashSet<u32> = HashSet::new();
    let seeds = generate_seed_vectors(n, &op_unsorted, cfg.initial_seeds, cfg.seed);
    for x in seeds {
        if tested_set.insert(x) {
            encode_test_vector(&mut cnf, &topo, x);
        }
        if prefix_is_sym {
            let dx = dual_vector(n, x);
            if tested_set.insert(dx) {
                encode_test_vector(&mut cnf, &topo, dx);
            }
        }
    }
    telemetry.timers.t_cnf_build_ms += t_cnf0.elapsed().as_secs_f64() * 1000.0;

    let mut final_status = CegarStatus::Timeout;
    let mut found_net: Option<Network> = None;
    let mut escalate_only = false;

    for round in 0..cfg.max_cegar_rounds {
        let elapsed_total_ms = start.elapsed().as_secs_f64() * 1000.0;
        if elapsed_total_ms >= cfg.total_timeout_ms as f64 {
            final_status = CegarStatus::Timeout;
            break;
        }
        let rem_total_ms = (cfg.total_timeout_ms as f64 - elapsed_total_ms).max(1.0) as u64;
        telemetry.cegar_rounds = round + 1;

        let (status, model, stats, ms) = if !escalate_only {
            let round_budget = SolveBudget {
                timeout_ms: Some(cfg.round_timeout_ms.min(rem_total_ms)),
                ..SolveBudget::default()
            };
            let (st, m, stats, ms) = cnf
                .solve_incremental(&[], round_budget)
                .expect("live incremental solver attached");
            telemetry.record_solver_stats(&stats, ms, st);
            if st == SolveStatus::Interrupted && cfg.portfolio_threads > 1 {
                telemetry.escalated_to_portfolio = true;
                escalate_only = true;
                let p_budget = SolveBudget {
                    timeout_ms: Some(cfg.portfolio_timeout_ms.min(rem_total_ms)),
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
                (pst, pm, pstats, pinit_ms + psolve_ms)
            } else {
                (st, m, stats, ms)
            }
        } else {
            let p_budget = SolveBudget {
                timeout_ms: Some(cfg.portfolio_timeout_ms.min(rem_total_ms)),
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
            (pst, pm, pstats, pinit_ms + psolve_ms)
        };
        let _ = (stats, ms);

        match status {
            SolveStatus::Unsat => {
                final_status = CegarStatus::Unsat;
                break;
            }
            SolveStatus::Interrupted => {
                final_status = CegarStatus::Timeout;
                break;
            }
            SolveStatus::Sat => {
                let t_ver = Instant::now();
                let m = model.expect("SAT must yield model");
                let tail = topo.decode(&m);
                let mut full = prefix.clone();
                full.extend(tail);

                let ver = verify_exhaustive_swar_comparators(n, &full);
                if ver.valid {
                    let net = Network::new(n, full).canonicalize_layers();
                    telemetry.timers.t_cegar_verify_ms += t_ver.elapsed().as_secs_f64() * 1000.0;
                    if cfg.max_size.is_none_or(|ms| net.size() <= ms)
                        && net.depth() <= cfg.target_depth
                    {
                        found_net = Some(net);
                        final_status = CegarStatus::Sat;
                        break;
                    }
                    let t_blk = Instant::now();
                    cnf.add_clause(&topo.blocking_clause(&m));
                    telemetry.timers.t_cnf_build_ms += t_blk.elapsed().as_secs_f64() * 1000.0;
                    continue;
                }

                // Collect diverse raw counterexamples x*, map to P(x*) in O(P).
                let sample_cap = (cfg.batch_size * 8).max(128);
                let raw_fail = collect_failing_inputs_diverse(n, &full, sample_cap);
                telemetry.timers.t_cegar_verify_ms += t_ver.elapsed().as_secs_f64() * 1000.0;

                let t_cnf = Instant::now();
                let mut mapped_fail: Vec<u32> = Vec::with_capacity(raw_fail.len());
                for x in raw_fail {
                    let mut v = x;
                    for &c in &prefix {
                        v = c.apply_u32(v);
                    }
                    if !tested_set.contains(&v) {
                        mapped_fail.push(v);
                    }
                }
                let batch = select_diverse_vectors(
                    n,
                    &mapped_fail,
                    &tested_set,
                    cfg.batch_size,
                    None,
                    cfg.seed.wrapping_add(round as u64 * 17),
                );
                if batch.is_empty() {
                    // Fallback: grab any counterexample mapped through P.
                    if let Some(x0) = ver.first_counterexample {
                        let mut v = x0;
                        for &c in &prefix {
                            v = c.apply_u32(v);
                        }
                        if tested_set.insert(v) {
                            encode_test_vector(&mut cnf, &topo, v);
                        } else {
                            // Should never happen for a sound encoding.
                            cnf.add_clause(&topo.blocking_clause(&m));
                        }
                    }
                } else {
                    for v in batch {
                        if tested_set.insert(v) {
                            encode_test_vector(&mut cnf, &topo, v);
                        }
                        if prefix_is_sym {
                            let dv = dual_vector(n, v);
                            if tested_set.insert(dv) {
                                encode_test_vector(&mut cnf, &topo, dv);
                            }
                        }
                    }
                }
                telemetry.timers.t_cnf_build_ms += t_cnf.elapsed().as_secs_f64() * 1000.0;
            }
        }
    }

    telemetry.vars = cnf.num_vars();
    telemetry.clauses = cnf.num_clauses();

    let mut lrat_verified = false;
    let mut cnf_path = None;
    let mut lrat_path = None;

    if final_status == CegarStatus::Unsat
        && let Some(ref dir) = cfg.certify_unsat_dir
        && !cnf.is_trivially_unsat()
    {
        let cert_clauses = cnf.export_clauses();
        match certify_unsat_cnf(
            cnf.num_vars(),
            &cert_clauses,
            dir,
            &cfg.certify_tag,
            Some(cfg.portfolio_timeout_ms),
        ) {
            Ok((cp, lp, _st, _ms)) => {
                lrat_verified = true;
                telemetry.lrat_verified = true;
                telemetry.cnf_path = Some(cp.clone());
                telemetry.lrat_path = Some(lp.clone());
                cnf_path = Some(cp);
                lrat_path = Some(lp);
            }
            Err(e) => {
                eprintln!("[cegar_sat] LRAT certification failed: {e}");
            }
        }
    }

    CegarResult {
        status: final_status,
        network: found_net,
        lrat_verified,
        cnf_path,
        lrat_path,
        final_test_count: tested_set.len(),
        telemetry,
    }
}
