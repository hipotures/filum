//! Shared SAT encoding, `nodus` solver wrappers, LRAT verification, and CEGAR utilities.

use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use nodus::{
    Lit, LratWriter, PinMode, PortfolioConfig, PortfolioSolver, SolveBudget, SolveStatus, Solver,
    SolverConfig, SolverStats,
};

use crate::network::Comparator;

/// Default external LRAT checker path relative to `$HOME`.
pub const LRAT_CHECK_REL_PATH: &str = "bin/lrat-check";

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Clone, Debug)]
pub struct Rng {
    state: u64,
}

impl Rng {
    #[inline]
    pub fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }
}

/// Selected `nodus` solving backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SatBackend {
    /// Single-threaded incremental `nodus::Solver` with optional assumptions.
    Incremental1T,
    /// Multi-threaded `nodus::PortfolioSolver` with optional static symmetry breaking.
    Portfolio { threads: usize, pin: PinMode },
    /// Single-threaded `nodus::Solver` with LRAT proof emission (`PROOF == true`).
    CertifiedLrat,
}

/// Zero-overhead phase timing breakdown recorded across one SAT-LNS or SAT-CEGAR run.
#[derive(Clone, Copy, Debug, Default)]
pub struct LnsPhaseTimers {
    /// `extract_window` + `output_bitset_of_comparators` + `op_unsorted`/`failing_ps` + `analyze_entry_set`.
    pub t_op_extract_ms: f64,
    /// `build_window_topology` + all `encode_window_vector` / `encode_test_vector` + `select_diverse_vectors`.
    pub t_cnf_build_ms: f64,
    /// `Solver`/`PortfolioSolver` clause-loading init + `stats.prefork_ms`.
    pub t_solver_init_prefork_ms: f64,
    /// Raw `SolverStats::prefork_ms` accumulated across solver calls.
    pub prefork_ms: f64,
    /// `solve_incremental` + `solve_portfolio` solve time (net of `t_solver_init_prefork_ms`).
    pub t_sat_solve_ms: f64,
    /// `verify_exhaustive_swar_comparators` + `prune_redundant` + `collect_failing_inputs_diverse`.
    pub t_cegar_verify_ms: f64,
    /// Harness wait / join / queue-empty time (populated by schedulers/benchmarks).
    pub t_barrier_idle_ms: f64,
}

/// Telemetry recorded across one SAT-CEGAR or SAT-LNS synthesis run.
#[derive(Clone, Debug, Default)]
pub struct SatTelemetry {
    pub vars: usize,
    pub clauses: usize,
    pub cegar_rounds: usize,
    pub sat_calls: usize,
    pub unsat_calls: usize,
    pub timeout_calls: usize,
    pub total_solve_ms: f64,
    pub conflicts: u64,
    pub propagations: u64,
    pub escalated_to_portfolio: bool,
    pub lrat_verified: bool,
    pub cnf_path: Option<PathBuf>,
    pub lrat_path: Option<PathBuf>,
    pub timers: LnsPhaseTimers,
}

impl SatTelemetry {
    pub fn record_solver_stats(&mut self, stats: &SolverStats, elapsed_ms: f64, status: SolveStatus) {
        self.record_solver_stats_split(stats, 0.0, elapsed_ms, status);
    }

    /// Records solver stats while splitting clause-load/prefork overhead from pure solve time.
    pub fn record_solver_stats_split(
        &mut self,
        stats: &SolverStats,
        init_overhead_ms: f64,
        solve_wall_ms: f64,
        status: SolveStatus,
    ) {
        self.total_solve_ms += init_overhead_ms + solve_wall_ms;
        self.conflicts += stats.agg_conflicts.max(stats.conflicts);
        self.propagations += stats.agg_propagations.max(stats.propagations);
        let prefork_clamped = stats.prefork_ms.clamp(0.0, solve_wall_ms.max(0.0));
        self.timers.prefork_ms += stats.prefork_ms;
        self.timers.t_solver_init_prefork_ms += init_overhead_ms + prefork_clamped;
        self.timers.t_sat_solve_ms += (solve_wall_ms - prefork_clamped).max(0.0);
        match status {
            SolveStatus::Sat => self.sat_calls += 1,
            SolveStatus::Unsat => self.unsat_calls += 1,
            SolveStatus::Interrupted => self.timeout_calls += 1,
        }
    }
}

/// Constant-foldable Boolean wire signal used when propagating fixed prefix/suffix gates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Signal {
    Const(bool),
    Var(Lit),
}

impl Signal {
    #[inline]
    pub fn from_bool(b: bool) -> Self {
        Self::Const(b)
    }

    #[inline]
    pub fn from_lit(lit: Lit) -> Self {
        Self::Var(lit)
    }

    #[inline]
    pub fn as_const(self) -> Option<bool> {
        match self {
            Self::Const(b) => Some(b),
            Self::Var(_) => None,
        }
    }
}

/// CNF builder that stores clauses in a flat CSR buffer (for replay/LRAT/portfolio)
/// and optionally forwards every new clause live to an incremental `nodus::Solver`.
/// When `store_clauses` is `false` (pure 1T incremental runs with no escalation/LRAT),
/// clauses are forwarded straight to the live solver with zero mirror memory overhead.
pub struct CnfBuilder {
    n_vars: usize,
    n_clauses: usize,
    store_clauses: bool,
    csr_lits: Vec<Lit>,
    csr_offsets: Vec<usize>,
    live_solver: Option<Solver>,
    unsat_trivial: bool,
}

/// Sorts and deduplicates literals in a clause by raw `Lit::code()`.
/// Returns `None` if the clause is a tautology (contains both `x` and `!x`).
#[inline]
pub fn normalize_clause(lits: &[Lit]) -> Option<Vec<Lit>> {
    if lits.len() <= 1 {
        return Some(lits.to_vec());
    }
    let mut out = lits.to_vec();
    out.sort_unstable();
    out.dedup();
    if out.windows(2).any(|w| w[0].code() == (w[1].code() ^ 1)) {
        return None;
    }
    Some(out)
}

impl CnfBuilder {
    /// Creates an empty CNF builder without a live solver.
    pub fn new() -> Self {
        Self {
            n_vars: 0,
            n_clauses: 0,
            store_clauses: true,
            csr_lits: Vec::new(),
            csr_offsets: vec![0],
            live_solver: None,
            unsat_trivial: false,
        }
    }

    /// Creates a CNF builder wired to a live incremental 1T `nodus::Solver`.
    /// When `store_clauses` is `false`, skips storing the CSR mirror (zero double-RAM
    /// for pure 1T incremental solves that never escalate or emit LRAT).
    pub fn with_incremental_solver_opt(cfg: SolverConfig, store_clauses: bool) -> Self {
        let mut solver = Solver::new(0, cfg);
        solver.reserve_vars(0);
        Self {
            n_vars: 0,
            n_clauses: 0,
            store_clauses,
            csr_lits: Vec::new(),
            csr_offsets: if store_clauses { vec![0] } else { Vec::new() },
            live_solver: Some(solver),
            unsat_trivial: false,
        }
    }

    /// Creates a CNF builder wired to a live incremental 1T `nodus::Solver` with CSR replay enabled.
    pub fn with_incremental_solver(cfg: SolverConfig) -> Self {
        Self::with_incremental_solver_opt(cfg, true)
    }

    #[inline]
    pub fn num_vars(&self) -> usize {
        self.n_vars
    }

    #[inline]
    pub fn num_clauses(&self) -> usize {
        self.n_clauses
    }

    /// Materializes stored clauses as `Vec<Vec<Lit>>` (for LRAT certification / debugging).
    pub fn export_clauses(&self) -> Vec<Vec<Lit>> {
        if !self.store_clauses || self.csr_offsets.len() <= 1 {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(self.csr_offsets.len() - 1);
        for w in self.csr_offsets.windows(2) {
            out.push(self.csr_lits[w[0]..w[1]].to_vec());
        }
        out
    }

    #[inline]
    pub fn is_trivially_unsat(&self) -> bool {
        self.unsat_trivial
    }

    #[inline]
    pub fn new_var(&mut self) -> Lit {
        let v = self.n_vars as u32;
        self.n_vars += 1;
        Lit::pos(v)
    }

    pub fn new_vars(&mut self, count: usize) -> Vec<Lit> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(self.new_var());
        }
        out
    }

    /// Reserves at least `n` variables in the live solver (if attached).
    pub fn sync_live_vars(&mut self) {
        if let Some(ref mut s) = self.live_solver {
            s.reserve_vars(self.n_vars);
        }
    }

    #[inline]
    fn push_normalized_slice(&mut self, lits: &[Lit]) {
        if lits.is_empty() {
            self.unsat_trivial = true;
        }
        if let Some(ref mut s) = self.live_solver {
            s.add_clause(lits);
        }
        if self.store_clauses {
            self.csr_lits.extend_from_slice(lits);
            self.csr_offsets.push(self.csr_lits.len());
        }
        self.n_clauses += 1;
    }

    /// Adds a normalized clause (deduplicated, tautologies dropped) using zero-alloc
    /// stack fast paths for lengths `<= 16`. Keeps DIMACS and `nodus` LRAT IDs 1:1.
    pub fn add_clause(&mut self, lits: &[Lit]) {
        match lits.len() {
            0 => self.push_normalized_slice(&[]),
            1 => self.add_unit(lits[0]),
            2 => self.add_binary(lits[0], lits[1]),
            3 => self.add_ternary(lits[0], lits[1], lits[2]),
            n if n <= 16 => {
                let mut buf = [Lit::pos(0); 16];
                buf[..n].copy_from_slice(lits);
                buf[..n].sort_unstable();
                if buf[..n].windows(2).any(|w| w[0].code() == (w[1].code() ^ 1)) {
                    return;
                }
                let mut len = 1usize;
                for i in 1..n {
                    if buf[i] != buf[len - 1] {
                        buf[len] = buf[i];
                        len += 1;
                    }
                }
                self.push_normalized_slice(&buf[..len]);
            }
            _ => {
                if let Some(owned) = normalize_clause(lits) {
                    self.push_normalized_slice(&owned);
                }
            }
        }
    }

    #[inline]
    pub fn add_unit(&mut self, a: Lit) {
        self.push_normalized_slice(&[a]);
    }

    #[inline]
    pub fn add_binary(&mut self, a: Lit, b: Lit) {
        let (x, y) = if a.code() <= b.code() { (a, b) } else { (b, a) };
        if x.code() == (y.code() ^ 1) {
            return;
        }
        if x == y {
            self.push_normalized_slice(&[x]);
        } else {
            self.push_normalized_slice(&[x, y]);
        }
    }

    #[inline]
    pub fn add_ternary(&mut self, a: Lit, b: Lit, c: Lit) {
        let (mut x, mut y, mut z) = (a, b, c);
        if x.code() > y.code() {
            std::mem::swap(&mut x, &mut y);
        }
        if y.code() > z.code() {
            std::mem::swap(&mut y, &mut z);
        }
        if x.code() > y.code() {
            std::mem::swap(&mut x, &mut y);
        }
        if x.code() == (y.code() ^ 1) || y.code() == (z.code() ^ 1) {
            return;
        }
        let mut buf = [x, y, z];
        let mut len = 1usize;
        if y != x {
            buf[len] = y;
            len += 1;
        }
        if z != y {
            buf[len] = z;
            len += 1;
        }
        self.push_normalized_slice(&buf[..len]);
    }

    /// Freezes a variable in the live solver so Gear-2 inprocessing preserves it.
    #[inline]
    pub fn freeze_var(&mut self, lit: Lit) {
        if let Some(ref mut s) = self.live_solver {
            s.reserve_vars(self.n_vars);
            s.freeze_var(lit.var());
        }
    }

    /// Freezes a variable without re-checking `reserve_vars` (caller must call `sync_live_vars()` first).
    #[inline]
    pub fn freeze_var_unchecked(&mut self, lit: Lit) {
        if let Some(ref mut s) = self.live_solver {
            s.freeze_var(lit.var());
        }
    }

    /// Returns the failed assumption literals from the most recent incremental `UNSAT` call.
    #[inline]
    pub fn failed_assumptions(&self) -> &[Lit] {
        self.live_solver
            .as_ref()
            .map_or(&[], Solver::failed_assumptions)
    }

    /// Solves using the live incremental 1T `nodus::Solver` with optional assumptions.
    pub fn solve_incremental(
        &mut self,
        assumptions: &[Lit],
        budget: SolveBudget,
    ) -> Option<(SolveStatus, Option<Vec<bool>>, SolverStats, f64)> {
        if self.unsat_trivial {
            return Some((SolveStatus::Unsat, None, SolverStats::default(), 0.0));
        }
        let s = self.live_solver.as_mut()?;
        s.reserve_vars(self.n_vars);
        let t0 = Instant::now();
        let status = s.solve_with_assumptions(assumptions, budget);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let stats = s.stats();
        let model = if status == SolveStatus::Sat {
            let mut m = Vec::with_capacity(self.n_vars);
            for v in 0..self.n_vars {
                m.push(s.value(Lit::pos(v as u32)).unwrap_or(false));
            }
            Some(m)
        } else {
            None
        };
        Some((status, model, stats, elapsed_ms))
    }

    /// Solves a snapshot of the current formula with `PortfolioSolver`.
    pub fn solve_portfolio(
        &self,
        threads: usize,
        pin: PinMode,
        enable_sym_break: bool,
        seed: u64,
        budget: SolveBudget,
    ) -> (SolveStatus, Option<Vec<bool>>, SolverStats, f64) {
        let (st, m, stats, init_ms, solve_ms) =
            self.solve_portfolio_timed(threads, pin, enable_sym_break, seed, budget);
        (st, m, stats, init_ms + solve_ms)
    }

    /// Same as [`Self::solve_portfolio`], returning `(init_ms, solve_wall_ms)` separately.
    pub fn solve_portfolio_timed(
        &self,
        threads: usize,
        pin: PinMode,
        enable_sym_break: bool,
        seed: u64,
        budget: SolveBudget,
    ) -> (SolveStatus, Option<Vec<bool>>, SolverStats, f64, f64) {
        if self.unsat_trivial {
            return (SolveStatus::Unsat, None, SolverStats::default(), 0.0, 0.0);
        }
        debug_assert!(
            self.store_clauses,
            "solve_portfolio_timed requires store_clauses == true"
        );
        solve_csr_portfolio_timed(
            self.n_vars,
            &self.csr_lits,
            &self.csr_offsets,
            threads,
            pin,
            enable_sym_break,
            seed,
            budget,
        )
    }
}

impl Default for CnfBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Solves a flat CSR CNF with `PortfolioSolver` (or 1T `Solver` when `threads == 1 && !enable_sym_break`).
#[allow(clippy::too_many_arguments)]
pub fn solve_csr_portfolio_timed(
    n_vars: usize,
    csr_lits: &[Lit],
    csr_offsets: &[usize],
    threads: usize,
    pin: PinMode,
    enable_sym_break: bool,
    seed: u64,
    budget: SolveBudget,
) -> (SolveStatus, Option<Vec<bool>>, SolverStats, f64, f64) {
    let mut base_cfg = SolverConfig::default();
    base_cfg.seed = seed;
    base_cfg.enable_sym_break = enable_sym_break;
    base_cfg.enable_xor = false;

    let t0 = Instant::now();
    if threads <= 1 && !enable_sym_break {
        let mut solver = Solver::new(n_vars, base_cfg);
        for w in csr_offsets.windows(2) {
            solver.add_clause(&csr_lits[w[0]..w[1]]);
        }
        let init_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let t_solve = Instant::now();
        let status = solver.solve(budget);
        let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
        let stats = solver.stats();
        let model = if status == SolveStatus::Sat {
            let mut m = Vec::with_capacity(n_vars);
            for v in 0..n_vars {
                m.push(solver.value(Lit::pos(v as u32)).unwrap_or(false));
            }
            Some(m)
        } else {
            None
        };
        return (status, model, stats, init_ms, solve_ms);
    }

    let pcfg = PortfolioConfig {
        threads: threads.max(1),
        pin,
        base_config: base_cfg,
    };
    let mut psolver = PortfolioSolver::new(n_vars, pcfg);
    for w in csr_offsets.windows(2) {
        psolver.add_clause(&csr_lits[w[0]..w[1]]);
    }
    let init_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t_solve = Instant::now();
    let status = psolver.solve(budget);
    let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
    let stats = psolver.stats();
    let model = if status == SolveStatus::Sat {
        let mut m = Vec::with_capacity(n_vars);
        for v in 0..n_vars {
            m.push(psolver.value(Lit::pos(v as u32)).unwrap_or(false));
        }
        Some(m)
    } else {
        None
    };
    (status, model, stats, init_ms, solve_ms)
}

/// Solves a standalone CNF with `nodus::PortfolioSolver` (or 1T `Solver` when `threads == 1`).
pub fn solve_cnf_portfolio(
    n_vars: usize,
    clauses: &[Vec<Lit>],
    threads: usize,
    pin: PinMode,
    enable_sym_break: bool,
    seed: u64,
    budget: SolveBudget,
) -> (SolveStatus, Option<Vec<bool>>, SolverStats, f64) {
    let (st, m, stats, init_ms, solve_ms) = solve_cnf_portfolio_timed(
        n_vars,
        clauses,
        threads,
        pin,
        enable_sym_break,
        seed,
        budget,
    );
    (st, m, stats, init_ms + solve_ms)
}

/// Standalone CNF solve returning `(init_load_ms, solve_wall_ms)` separately for profiling.
pub fn solve_cnf_portfolio_timed(
    n_vars: usize,
    clauses: &[Vec<Lit>],
    threads: usize,
    pin: PinMode,
    enable_sym_break: bool,
    seed: u64,
    budget: SolveBudget,
) -> (SolveStatus, Option<Vec<bool>>, SolverStats, f64, f64) {
    let mut base_cfg = SolverConfig::default();
    base_cfg.seed = seed;
    base_cfg.enable_sym_break = enable_sym_break;
    base_cfg.enable_xor = false;

    let t0 = Instant::now();
    if threads <= 1 && !enable_sym_break {
        let mut solver = Solver::new(n_vars, base_cfg);
        for cl in clauses {
            solver.add_clause(cl);
        }
        let init_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let t_solve = Instant::now();
        let status = solver.solve(budget);
        let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
        let stats = solver.stats();
        let model = if status == SolveStatus::Sat {
            let mut m = Vec::with_capacity(n_vars);
            for v in 0..n_vars {
                m.push(solver.value(Lit::pos(v as u32)).unwrap_or(false));
            }
            Some(m)
        } else {
            None
        };
        return (status, model, stats, init_ms, solve_ms);
    }

    let pcfg = PortfolioConfig {
        threads: threads.max(1),
        pin,
        base_config: base_cfg,
    };
    let mut psolver = PortfolioSolver::new(n_vars, pcfg);
    for cl in clauses {
        psolver.add_clause(cl);
    }
    let init_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t_solve = Instant::now();
    let status = psolver.solve(budget);
    let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
    let stats = psolver.stats();
    let model = if status == SolveStatus::Sat {
        let mut m = Vec::with_capacity(n_vars);
        for v in 0..n_vars {
            m.push(psolver.value(Lit::pos(v as u32)).unwrap_or(false));
        }
        Some(m)
    } else {
        None
    };
    (status, model, stats, init_ms, solve_ms)
}

/// Encodes `sum(lits) <= 1` using pairwise binary clauses.
pub fn encode_at_most_one_pairwise(cnf: &mut CnfBuilder, lits: &[Lit]) {
    for i in 0..lits.len() {
        for j in (i + 1)..lits.len() {
            cnf.add_binary(!lits[i], !lits[j]);
        }
    }
}

/// Encodes `sum(lits) <= 1` using Sinz sequential counter encoding (`O(n)` clauses and vars).
pub fn encode_at_most_one_sinz(cnf: &mut CnfBuilder, lits: &[Lit]) {
    let n = lits.len();
    if n <= 1 {
        return;
    }
    if n <= 5 {
        encode_at_most_one_pairwise(cnf, lits);
        return;
    }
    let s = cnf.new_vars(n - 1);
    cnf.add_binary(!lits[0], s[0]);
    for i in 1..(n - 1) {
        cnf.add_binary(!lits[i], s[i]);
        cnf.add_binary(!s[i - 1], s[i]);
        cnf.add_binary(!lits[i], !s[i - 1]);
    }
    cnf.add_binary(!lits[n - 1], !s[n - 2]);
}

/// Encodes `sum(lits) <= 1` using the Commander encoding (group size 3).
pub fn encode_at_most_one_commander(cnf: &mut CnfBuilder, lits: &[Lit]) {
    if lits.len() <= 5 {
        encode_at_most_one_pairwise(cnf, lits);
        return;
    }
    let mut commanders = Vec::with_capacity(lits.len().div_ceil(3));
    for chunk in lits.chunks(3) {
        if chunk.len() == 1 {
            commanders.push(chunk[0]);
            continue;
        }
        encode_at_most_one_pairwise(cnf, chunk);
        let cmd = cnf.new_var();
        let mut clause = Vec::with_capacity(chunk.len() + 1);
        clause.push(!cmd);
        for &l in chunk {
            cnf.add_binary(!l, cmd);
            clause.push(l);
        }
        cnf.add_clause(&clause);
        commanders.push(cmd);
    }
    encode_at_most_one_commander(cnf, &commanders);
}

/// Encodes `sum(lits) == 1` (using pairwise for small sets, Sinz sequential counter otherwise).
pub fn encode_exactly_one(cnf: &mut CnfBuilder, lits: &[Lit]) {
    assert!(!lits.is_empty(), "encode_exactly_one requires at least one literal");
    if lits.len() == 1 {
        cnf.add_unit(lits[0]);
        return;
    }
    cnf.add_clause(lits);
    encode_at_most_one_sinz(cnf, lits);
}

/// Encodes `sum(lits) <= k` using Sinz sequential counter encoding.
///
/// Returns the final column literals `s[n-1][0..k]` where `!s[n-1][j]` enforces `sum <= j`
/// if later tightened via assumptions (for `j < k`).
pub fn encode_at_most_k_sinz(cnf: &mut CnfBuilder, lits: &[Lit], k: usize) -> Vec<Lit> {
    let n = lits.len();
    if k >= n {
        return Vec::new();
    }
    if k == 0 {
        for &l in lits {
            cnf.add_unit(!l);
        }
        return Vec::new();
    }
    if k == 1 {
        encode_at_most_one_sinz(cnf, lits);
        return Vec::new();
    }

    // s[i][j] means "at least j+1 literals among lits[0..=i] are true" for 0 <= j < k.
    let mut prev = cnf.new_vars(k);
    // Row 0:
    cnf.add_binary(!lits[0], prev[0]);
    for &p in &prev[1..] {
        cnf.add_unit(!p);
    }

    for &x in &lits[1..(n - 1)] {
        let curr = cnf.new_vars(k);
        cnf.add_binary(!x, curr[0]);
        cnf.add_binary(!prev[0], curr[0]);
        for j in 1..k {
            cnf.add_binary(!prev[j], curr[j]);
            cnf.add_ternary(!x, !prev[j - 1], curr[j]);
        }
        // Overflow: cannot have x && prev[k-1].
        cnf.add_binary(!x, !prev[k - 1]);
        prev = curr;
    }

    // Final literal cannot trigger overflow.
    cnf.add_binary(!lits[n - 1], !prev[k - 1]);
    prev
}

/// Encodes an incremental truncated Totalizer for `sum(lits) >= k` (dual cardinality counter).
///
/// Returns root output literals `out[0..min(lits.len(), max_k)]` where `out[r] => (sum(lits) >= r + 1)`.
/// Assuming `out[s - 1]` enforces `sum(lits) >= s` with arc-consistency via unit propagation,
/// and relaxing to `out[s' - 1]` (`s' < s`) in a subsequent incremental solve reuses all learned clauses.
pub fn encode_at_least_k_totalizer(cnf: &mut CnfBuilder, lits: &[Lit], max_k: usize) -> Vec<Lit> {
    let n = lits.len();
    if max_k == 0 || n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![lits[0]];
    }
    let mid = n / 2;
    let left = encode_at_least_k_totalizer(cnf, &lits[..mid], max_k);
    let right = encode_at_least_k_totalizer(cnf, &lits[mid..], max_k);
    let cap = (left.len() + right.len()).min(max_k);
    let out = cnf.new_vars(cap);
    for a in 0..=left.len().min(cap) {
        let b_max = right.len().min(cap.saturating_sub(a));
        for b in 0..=b_max {
            let k = a + b;
            if k >= cap {
                continue;
            }
            match (a < left.len(), b < right.len()) {
                (true, true) => cnf.add_ternary(left[a], right[b], !out[k]),
                (true, false) => cnf.add_binary(left[a], !out[k]),
                (false, true) => cnf.add_binary(right[b], !out[k]),
                (false, false) => cnf.add_unit(!out[k]),
            }
        }
    }
    out
}

/// Polarity for exact one-sided monotone sorting-network encoding (`3` clauses/comparator vs `6`).
///
/// Because comparator networks are monotone and preserve Hamming weight `w`:
/// - `Upper` (`w >= n/2`): enforces `z >= y_true` pointwise and asserts `z_final[0..n-w] == 0`.
/// - `Lower` (`w < n/2`): enforces `z <= y_true` pointwise and asserts `z_final[n-w..n] == 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MonotonePolarity {
    Upper,
    Lower,
}

/// Encodes one-sided monotone conditional comparator semantics (`3` clauses instead of `6`).
#[inline]
pub fn encode_comparator_guarded_monotone(
    cnf: &mut CnfBuilder,
    g: Lit,
    in_i: Lit,
    in_j: Lit,
    out_i: Lit,
    out_j: Lit,
    pol: MonotonePolarity,
) {
    let ng = !g;
    match pol {
        MonotonePolarity::Upper => {
            // out_i >= min(in_i, in_j) = in_i & in_j
            cnf.add_clause(&[ng, !in_i, !in_j, out_i]);
            // out_j >= max(in_i, in_j) = in_i | in_j
            cnf.add_ternary(ng, !in_i, out_j);
            cnf.add_ternary(ng, !in_j, out_j);
        }
        MonotonePolarity::Lower => {
            // out_i <= min(in_i, in_j) = in_i & in_j
            cnf.add_ternary(ng, in_i, !out_i);
            cnf.add_ternary(ng, in_j, !out_i);
            // out_j <= max(in_i, in_j) = in_i | in_j
            cnf.add_clause(&[ng, in_i, in_j, !out_j]);
        }
    }
}

/// Encodes one-sided monotone conditional comparator semantics for `Signal` inputs.
pub fn encode_comparator_guarded_signal_monotone(
    cnf: &mut CnfBuilder,
    g: Lit,
    in_i: Signal,
    in_j: Signal,
    out_i: Lit,
    out_j: Lit,
    pol: MonotonePolarity,
) {
    match (in_i, in_j) {
        (Signal::Var(a), Signal::Var(b)) => {
            encode_comparator_guarded_monotone(cnf, g, a, b, out_i, out_j, pol)
        }
        (Signal::Const(false), Signal::Var(b)) | (Signal::Var(b), Signal::Const(false)) => {
            match pol {
                MonotonePolarity::Upper => {
                    // out_i >= false (vacuous), out_j >= b
                    cnf.add_ternary(!g, !b, out_j);
                }
                MonotonePolarity::Lower => {
                    // out_i <= false, out_j <= b
                    cnf.add_binary(!g, !out_i);
                    cnf.add_ternary(!g, b, !out_j);
                }
            }
        }
        (Signal::Const(true), Signal::Var(b)) | (Signal::Var(b), Signal::Const(true)) => {
            match pol {
                MonotonePolarity::Upper => {
                    // out_i >= b, out_j >= true
                    cnf.add_ternary(!g, !b, out_i);
                    cnf.add_binary(!g, out_j);
                }
                MonotonePolarity::Lower => {
                    // out_i <= b, out_j <= true (vacuous)
                    cnf.add_ternary(!g, b, !out_i);
                }
            }
        }
        (Signal::Const(a), Signal::Const(b)) => {
            let lo = a && b;
            let hi = a || b;
            match pol {
                MonotonePolarity::Upper => {
                    if lo {
                        cnf.add_binary(!g, out_i);
                    }
                    if hi {
                        cnf.add_binary(!g, out_j);
                    }
                }
                MonotonePolarity::Lower => {
                    if !lo {
                        cnf.add_binary(!g, !out_i);
                    }
                    if !hi {
                        cnf.add_binary(!g, !out_j);
                    }
                }
            }
        }
    }
}

/// Encodes one-sided monotone conditional wire passthrough (`1` clause instead of `2`).
#[inline]
pub fn encode_passthrough_guarded_signal_monotone(
    cnf: &mut CnfBuilder,
    u: Lit,
    in_i: Signal,
    out_i: Lit,
    pol: MonotonePolarity,
) {
    match (in_i, pol) {
        (Signal::Var(a), MonotonePolarity::Upper) => cnf.add_ternary(!u, !a, out_i),
        (Signal::Var(a), MonotonePolarity::Lower) => cnf.add_ternary(!u, a, !out_i),
        (Signal::Const(true), MonotonePolarity::Upper) => cnf.add_binary(!u, out_i),
        (Signal::Const(false), MonotonePolarity::Upper) => {}
        (Signal::Const(false), MonotonePolarity::Lower) => cnf.add_binary(!u, !out_i),
        (Signal::Const(true), MonotonePolarity::Lower) => {}
    }
}

/// Encodes one-sided monotone unconditional comparator `(in_i, in_j) -> (min, max)` (`3` clauses vs `6`).
pub fn encode_comparator_fixed_signal_monotone(
    cnf: &mut CnfBuilder,
    in_i: Signal,
    in_j: Signal,
    pol: MonotonePolarity,
) -> (Signal, Signal) {
    match (in_i, in_j) {
        (Signal::Const(a), Signal::Const(b)) => (Signal::Const(a && b), Signal::Const(a || b)),
        (Signal::Const(false), Signal::Var(b)) | (Signal::Var(b), Signal::Const(false)) => {
            (Signal::Const(false), Signal::Var(b))
        }
        (Signal::Const(true), Signal::Var(b)) | (Signal::Var(b), Signal::Const(true)) => {
            (Signal::Var(b), Signal::Const(true))
        }
        (Signal::Var(a), Signal::Var(b)) if a == b => (Signal::Var(a), Signal::Var(b)),
        (Signal::Var(a), Signal::Var(b)) => {
            let lo = cnf.new_var();
            let hi = cnf.new_var();
            match pol {
                MonotonePolarity::Upper => {
                    cnf.add_ternary(!a, !b, lo);
                    cnf.add_binary(!a, hi);
                    cnf.add_binary(!b, hi);
                }
                MonotonePolarity::Lower => {
                    cnf.add_binary(a, !lo);
                    cnf.add_binary(b, !lo);
                    cnf.add_ternary(a, b, !hi);
                }
            }
            (Signal::Var(lo), Signal::Var(hi))
        }
    }
}

/// Propagates wires through a fixed suffix using one-sided monotone gates and asserts
/// only the minority-bit sorted output zone (`0..n-weight` for `Upper`, `n-weight..n` for `Lower`).
pub fn encode_fixed_suffix_and_assert_sorted_monotone(
    cnf: &mut CnfBuilder,
    wires: &mut [Signal],
    suffix: &[Comparator],
    weight: usize,
    pol: MonotonePolarity,
) {
    for &c in suffix {
        let i = c.i as usize;
        let j = c.j as usize;
        let (lo, hi) = encode_comparator_fixed_signal_monotone(cnf, wires[i], wires[j], pol);
        wires[i] = lo;
        wires[j] = hi;
    }
    let n = wires.len();
    let zeros = n - weight;
    match pol {
        MonotonePolarity::Upper => {
            for &sig in &wires[..zeros] {
                encode_signal_eq(cnf, sig, false);
            }
        }
        MonotonePolarity::Lower => {
            for &sig in &wires[zeros..] {
                encode_signal_eq(cnf, sig, true);
            }
        }
    }
}

/// Encodes conditional comparator semantics:
/// if `g` is true then `out_i = in_i & in_j` and `out_j = in_i | in_j`.
#[inline]
pub fn encode_comparator_guarded(
    cnf: &mut CnfBuilder,
    g: Lit,
    in_i: Lit,
    in_j: Lit,
    out_i: Lit,
    out_j: Lit,
) {
    let ng = !g;
    // out_i = min(in_i, in_j) = in_i & in_j
    cnf.add_ternary(ng, in_i, !out_i);
    cnf.add_ternary(ng, in_j, !out_i);
    cnf.add_clause(&[ng, !in_i, !in_j, out_i]);
    // out_j = max(in_i, in_j) = in_i | in_j
    cnf.add_ternary(ng, !in_i, out_j);
    cnf.add_ternary(ng, !in_j, out_j);
    cnf.add_clause(&[ng, in_i, in_j, !out_j]);
}

/// Encodes conditional comparator semantics when `in_i` and `in_j` are `Signal`s.
pub fn encode_comparator_guarded_signal(
    cnf: &mut CnfBuilder,
    g: Lit,
    in_i: Signal,
    in_j: Signal,
    out_i: Lit,
    out_j: Lit,
) {
    match (in_i, in_j) {
        (Signal::Var(a), Signal::Var(b)) => encode_comparator_guarded(cnf, g, a, b, out_i, out_j),
        (Signal::Const(false), Signal::Var(b)) => {
            cnf.add_binary(!g, !out_i);
            cnf.add_ternary(!g, !b, out_j);
            cnf.add_ternary(!g, b, !out_j);
        }
        (Signal::Const(true), Signal::Var(b)) => {
            cnf.add_ternary(!g, !b, out_i);
            cnf.add_ternary(!g, b, !out_i);
            cnf.add_binary(!g, out_j);
        }
        (Signal::Var(a), Signal::Const(false)) => {
            cnf.add_binary(!g, !out_i);
            cnf.add_ternary(!g, !a, out_j);
            cnf.add_ternary(!g, a, !out_j);
        }
        (Signal::Var(a), Signal::Const(true)) => {
            cnf.add_ternary(!g, !a, out_i);
            cnf.add_ternary(!g, a, !out_i);
            cnf.add_binary(!g, out_j);
        }
        (Signal::Const(a), Signal::Const(b)) => {
            let lo = a && b;
            let hi = a || b;
            cnf.add_binary(!g, if lo { out_i } else { !out_i });
            cnf.add_binary(!g, if hi { out_j } else { !out_j });
        }
    }
}

/// Encodes conditional wire passthrough: if `u` is true then `out_i = in_i`.
#[inline]
pub fn encode_passthrough_guarded(cnf: &mut CnfBuilder, u: Lit, in_i: Lit, out_i: Lit) {
    let nu = !u;
    cnf.add_ternary(nu, !in_i, out_i);
    cnf.add_ternary(nu, in_i, !out_i);
}

/// Encodes conditional wire passthrough for a `Signal`.
#[inline]
pub fn encode_passthrough_guarded_signal(cnf: &mut CnfBuilder, u: Lit, in_i: Signal, out_i: Lit) {
    match in_i {
        Signal::Var(a) => encode_passthrough_guarded(cnf, u, a, out_i),
        Signal::Const(b) => cnf.add_binary(!u, if b { out_i } else { !out_i }),
    }
}

/// Encodes unconditional comparator `(in_i, in_j) -> (min, max)` with full constant folding.
pub fn encode_comparator_fixed_signal(
    cnf: &mut CnfBuilder,
    in_i: Signal,
    in_j: Signal,
) -> (Signal, Signal) {
    match (in_i, in_j) {
        (Signal::Const(a), Signal::Const(b)) => (Signal::Const(a && b), Signal::Const(a || b)),
        (Signal::Const(false), Signal::Var(b)) | (Signal::Var(b), Signal::Const(false)) => {
            (Signal::Const(false), Signal::Var(b))
        }
        (Signal::Const(true), Signal::Var(b)) | (Signal::Var(b), Signal::Const(true)) => {
            (Signal::Var(b), Signal::Const(true))
        }
        (Signal::Var(a), Signal::Var(b)) if a == b => (Signal::Var(a), Signal::Var(b)),
        (Signal::Var(a), Signal::Var(b)) => {
            let lo = cnf.new_var();
            let hi = cnf.new_var();
            // lo = a & b
            cnf.add_binary(a, !lo);
            cnf.add_binary(b, !lo);
            cnf.add_ternary(!a, !b, lo);
            // hi = a | b
            cnf.add_binary(!a, hi);
            cnf.add_binary(!b, hi);
            cnf.add_ternary(a, b, !hi);
            (Signal::Var(lo), Signal::Var(hi))
        }
    }
}

/// Forces a `Signal` to take Boolean value `val` via a unit clause (or marks UNSAT if contradicted).
#[inline]
pub fn encode_signal_eq(cnf: &mut CnfBuilder, sig: Signal, val: bool) {
    match sig {
        Signal::Const(c) => {
            if c != val {
                cnf.add_clause(&[]);
            }
        }
        Signal::Var(l) => cnf.add_unit(if val { l } else { !l }),
    }
}

/// Propagates a wire array through a fixed comparator list with constant folding,
/// then asserts the sorted unit output clauses for Hamming weight `weight`.
pub fn encode_fixed_suffix_and_assert_sorted(
    cnf: &mut CnfBuilder,
    wires: &mut [Signal],
    suffix: &[Comparator],
    weight: usize,
) {
    for &c in suffix {
        let i = c.i as usize;
        let j = c.j as usize;
        let (lo, hi) = encode_comparator_fixed_signal(cnf, wires[i], wires[j]);
        wires[i] = lo;
        wires[j] = hi;
    }
    let n = wires.len();
    let zeros = n - weight;
    for (idx, &sig) in wires.iter().enumerate() {
        encode_signal_eq(cnf, sig, idx >= zeros);
    }
}

/// Dual-reversal image of comparator `(i, j)` on `n` wires: `(n-1-j, n-1-i)`.
#[inline]
pub fn mirror_comparator(n: usize, c: Comparator) -> Comparator {
    Comparator::new((n - 1 - c.j as usize) as u8, (n - 1 - c.i as usize) as u8)
}

/// Dual-reversal complement of an `n`-bit 0-1 vector: reverses bit order and flips all bits.
#[inline]
pub fn dual_vector(n: usize, v: u32) -> u32 {
    if n == 0 {
        return 0;
    }
    let mask = if n >= 32 { !0u32 } else { (1u32 << n) - 1 };
    let rev = v.reverse_bits() >> (32 - n);
    (!rev) & mask
}

/// Returns `true` if a comparator slice is self-dual as a set of parallel ASAP layers.
pub fn is_slice_self_dual(n: usize, comps: &[Comparator]) -> bool {
    let layers = crate::network::compute_layers(n, comps);
    for layer in layers {
        for &c in &layer {
            let m = mirror_comparator(n, c);
            if !layer.contains(&m) {
                return false;
            }
        }
    }
    true
}

/// Propagates an input 0-1 vector `x` through a fixed comparator slice using raw `u32` bits.
#[inline]
pub fn propagate_fixed_u32(comps: &[Comparator], mut x: u32) -> u32 {
    for &c in comps {
        x = c.apply_u32(x);
    }
    x
}

/// Returns the first adjacent inversion index `i` where `bit(y, i) == 1 && bit(y, i+1) == 0`,
/// or `None` if sorted.
#[inline]
pub fn earliest_inversion(y: u32, n: usize) -> Option<usize> {
    if n <= 1 {
        return None;
    }
    let mask = if n >= 32 { !0u32 } else { (1u32 << n) - 1 };
    let inv = (y & !(y >> 1)) & (mask >> 1);
    if inv == 0 {
        None
    } else {
        Some(inv.trailing_zeros() as usize)
    }
}

/// Selects up to `max_count` diverse 0-1 vectors from `candidates`, excluding `excluded`.
///
/// Strategy:
/// 1. Round-robin stratify by Hamming weight (middle weights first — highest entropy).
/// 2. Within the pool, prefer distinct earliest-inversion positions (when `after_net` is given).
/// 3. Break ties with greedy farthest-first Hamming distance against already-chosen vectors.
pub fn select_diverse_vectors(
    n: usize,
    candidates: &[u32],
    excluded: &HashSet<u32>,
    max_count: usize,
    after_net: Option<&[Comparator]>,
    seed: u64,
) -> Vec<u32> {
    if max_count == 0 || candidates.is_empty() {
        return Vec::new();
    }
    let mut rng = Rng::new(seed);
    let mut avail: Vec<u32> = Vec::with_capacity(candidates.len());
    let mut seen_local = HashSet::with_capacity(candidates.len());
    for &v in candidates {
        if !excluded.contains(&v) && seen_local.insert(v) {
            avail.push(v);
        }
    }
    if avail.len() <= max_count {
        return avail;
    }

    // Shuffle deterministically to avoid integer-order bias.
    for i in (1..avail.len()).rev() {
        let j = rng.gen_range(i + 1);
        avail.swap(i, j);
    }

    // Cap working pool to keep farthest-first selection fast even if candidates is huge.
    let work_cap = (max_count * 16).max(512).min(avail.len());
    avail.truncate(work_cap);

    // Group by Hamming weight, prioritizing middle weights.
    let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
    for &v in &avail {
        let w = v.count_ones() as usize;
        if w <= n {
            buckets[w].push(v);
        }
    }
    let mut weight_order: Vec<usize> = (1..n).collect();
    let mid = n / 2;
    weight_order.sort_by_key(|&w| w.abs_diff(mid));

    let mut chosen: Vec<u32> = Vec::with_capacity(max_count);
    let mut chosen_set: HashSet<u32> = HashSet::with_capacity(max_count);
    let mut seen_inv: HashSet<usize> = HashSet::with_capacity(n);

    // First pass: one representative per Hamming weight (preferring new earliest inversion).
    for &w in &weight_order {
        if chosen.len() >= max_count {
            return chosen;
        }
        let b = &buckets[w];
        if b.is_empty() {
            continue;
        }
        let mut pick_idx = 0usize;
        if let Some(net) = after_net {
            if let Some((idx, _)) = b.iter().enumerate().find(|&(_, &v)| {
                let y = propagate_fixed_u32(net, v);
                earliest_inversion(y, n).is_some_and(|inv| !seen_inv.contains(&inv))
            }) {
                pick_idx = idx;
            }
        } else if !chosen.is_empty() {
            let mut best_d = 0u32;
            for (idx, &v) in b.iter().enumerate() {
                let d = chosen.iter().map(|&c| (v ^ c).count_ones()).min().unwrap_or(0);
                if d > best_d {
                    best_d = d;
                    pick_idx = idx;
                }
            }
        }
        let v = b[pick_idx];
        if let Some(net) = after_net
            && let Some(inv) = earliest_inversion(propagate_fixed_u32(net, v), n)
        {
            seen_inv.insert(inv);
        }
        chosen.push(v);
        chosen_set.insert(v);
    }

    // Second pass: greedy farthest-first Hamming distance across remaining working pool.
    let mut min_dist: Vec<u32> = avail
        .iter()
        .map(|&v| {
            if chosen_set.contains(&v) {
                0
            } else {
                chosen.iter().map(|&c| (v ^ c).count_ones()).min().unwrap_or(n as u32)
            }
        })
        .collect();

    while chosen.len() < max_count {
        let mut best_i: Option<usize> = None;
        let mut best_score = 0u32;
        for (i, &v) in avail.iter().enumerate() {
            if chosen_set.contains(&v) {
                continue;
            }
            let mut score = min_dist[i] * 2;
            if let Some(net) = after_net
                && let Some(inv) = earliest_inversion(propagate_fixed_u32(net, v), n)
                && !seen_inv.contains(&inv)
            {
                score += 3;
            }
            if best_i.is_none() || score > best_score {
                best_i = Some(i);
                best_score = score;
            }
        }
        let Some(bi) = best_i else { break };
        let v = avail[bi];
        chosen.push(v);
        chosen_set.insert(v);
        if let Some(net) = after_net
            && let Some(inv) = earliest_inversion(propagate_fixed_u32(net, v), n)
        {
            seen_inv.insert(inv);
        }
        for (i, &cand) in avail.iter().enumerate() {
            let d = (cand ^ v).count_ones();
            if d < min_dist[i] {
                min_dist[i] = d;
            }
        }
    }

    chosen
}

/// Generates high-ROI Round-0 seed vectors for full-network synthesis with optional fixed prefix:
/// single-inversion vectors, middle Hamming weights, and farthest-first samples.
pub fn generate_seed_vectors(
    n: usize,
    op_vectors: &[u32],
    max_seeds: usize,
    seed: u64,
) -> Vec<u32> {
    if max_seeds == 0 || n <= 1 {
        return Vec::new();
    }
    let mut seeds = Vec::with_capacity(max_seeds);
    let mut seen = HashSet::with_capacity(max_seeds);

    // 1. If we have exact O(P) vectors (already non-sorted filtered), include single-inversion
    //    patterns present in O(P) first.
    let op_set: Option<HashSet<u32>> = if !op_vectors.is_empty() {
        Some(op_vectors.iter().copied().collect())
    } else {
        None
    };

    for i in 0..(n - 1) {
        if seeds.len() >= max_seeds {
            return seeds;
        }
        // 0^i 1 0 1^(n-2-i)
        let tail_ones = if i + 2 >= n {
            0u32
        } else {
            ((1u32 << (n - i - 2)) - 1) << (i + 2)
        };
        let v = (1u32 << i) | tail_ones;
        let allowed = op_set.as_ref().is_none_or(|s| s.contains(&v));
        if allowed && seen.insert(v) {
            seeds.push(v);
        }
    }

    // 2. Also add 1-0 alternating patterns if present.
    if n <= 31 {
        let mask = (1u32 << n) - 1;
        for &pat in &[0x5555_5555u32 & mask, 0xAAAA_AAAAu32 & mask] {
            if seeds.len() < max_seeds
                && pat != 0
                && pat != mask
                && op_set.as_ref().is_none_or(|s| s.contains(&pat))
                && seen.insert(pat)
            {
                seeds.push(pat);
            }
        }
    }

    // 3. Fill the remainder with diverse vectors from `op_vectors` (or generated middle-weight vectors).
    if seeds.len() < max_seeds {
        let need = max_seeds - seeds.len();
        if !op_vectors.is_empty() {
            let more = select_diverse_vectors(n, op_vectors, &seen, need, None, seed);
            for v in more {
                if seen.insert(v) {
                    seeds.push(v);
                }
            }
        } else {
            let mut rng = Rng::new(seed);
            let mid = n / 2;
            let mut attempts = 0usize;
            while seeds.len() < max_seeds && attempts < need * 64 {
                attempts += 1;
                let w = match attempts % 3 {
                    0 => mid.max(1),
                    1 => (mid + 1).min(n - 1),
                    _ => mid.saturating_sub(1).max(1),
                };
                let v = random_vector_of_weight(n, w, &mut rng);
                if seen.insert(v) {
                    seeds.push(v);
                }
            }
        }
    }

    seeds
}

fn random_vector_of_weight(n: usize, weight: usize, rng: &mut Rng) -> u32 {
    let mut idxs: [u8; 32] = [0; 32];
    for (k, slot) in idxs[..n].iter_mut().enumerate() {
        *slot = k as u8;
    }
    for i in (1..n).rev() {
        let j = rng.gen_range(i + 1);
        idxs.swap(i, j);
    }
    let mut v = 0u32;
    for &idx in &idxs[..weight.min(n)] {
        v |= 1u32 << idx;
    }
    v
}

/// Writes a CNF formula to DIMACS format matching `nodus`'s exact 1-based clause IDs.
pub fn write_dimacs(path: &Path, n_vars: usize, clauses: &[Vec<Lit>]) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    let f = File::create(path).map_err(|e| format!("failed to create {}: {e}", path.display()))?;
    let mut w = BufWriter::with_capacity(65536, f);
    writeln!(w, "p cnf {n_vars} {}", clauses.len())
        .map_err(|e| format!("failed to write DIMACS header: {e}"))?;
    for cl in clauses {
        for &l in cl {
            write!(w, "{} ", l.to_dimacs())
                .map_err(|e| format!("failed to write DIMACS lit: {e}"))?;
        }
        writeln!(w, "0").map_err(|e| format!("failed to write DIMACS end: {e}"))?;
    }
    w.flush()
        .map_err(|e| format!("failed to flush DIMACS file: {e}"))?;
    Ok(())
}

/// Returns the path to `$HOME/bin/lrat-check` if it exists.
pub fn lrat_check_binary() -> Option<PathBuf> {
    let home = std::env::var("HOME").ok()?;
    let p = PathBuf::from(home).join(LRAT_CHECK_REL_PATH);
    if p.exists() { Some(p) } else { None }
}

/// Verifies an emitted `(cnf_path, lrat_path)` pair externally with `$HOME/bin/lrat-check`.
pub fn check_lrat_external(cnf_path: &Path, lrat_path: &Path) -> Result<String, String> {
    let bin = lrat_check_binary()
        .ok_or_else(|| format!("external lrat-check not found under $HOME/{LRAT_CHECK_REL_PATH}"))?;
    let out = Command::new(&bin)
        .arg(cnf_path)
        .arg(lrat_path)
        .output()
        .map_err(|e| format!("failed to execute {}: {e}", bin.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    if out.status.success() && stdout.contains("VERIFIED") {
        Ok(stdout.trim().to_string())
    } else {
        Err(format!(
            "lrat-check failed (status={:?}): stdout={} stderr={}",
            out.status.code(),
            stdout.trim(),
            stderr.trim()
        ))
    }
}

/// Re-solves a standalone CNF with `nodus` LRAT proof emission (`PROOF == true`)
/// and verifies the UNSAT proof externally using `$HOME/bin/lrat-check`.
pub fn certify_unsat_cnf(
    n_vars: usize,
    clauses: &[Vec<Lit>],
    out_dir: &Path,
    tag: &str,
    timeout_ms: Option<u64>,
) -> Result<(PathBuf, PathBuf, SolverStats, f64), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;
    let cnf_path = out_dir.join(format!("{tag}.cnf"));
    let lrat_path = out_dir.join(format!("{tag}.lrat"));

    let norm_clauses: Vec<Vec<Lit>> = clauses.iter().filter_map(|c| normalize_clause(c)).collect();
    write_dimacs(&cnf_path, n_vars, &norm_clauses)?;

    let lrat_file = File::create(&lrat_path)
        .map_err(|e| format!("failed to create {}: {e}", lrat_path.display()))?;
    let mut cfg = SolverConfig::default();
    cfg.enable_sym_break = false;
    let mut solver = Solver::new(n_vars, cfg);
    solver.attach_lrat(LratWriter::new(Box::new(lrat_file)));
    for cl in &norm_clauses {
        solver.add_clause(cl);
    }

    let budget = SolveBudget {
        timeout_ms,
        ..SolveBudget::default()
    };
    let t0 = Instant::now();
    let status = solver.solve(budget);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    solver
        .flush_lrat()
        .map_err(|e| format!("failed to flush LRAT proof: {e}"))?;
    let stats = solver.stats();

    if status != SolveStatus::Unsat {
        return Err(format!("expected UNSAT during LRAT certification, got {status:?}"));
    }

    check_lrat_external(&cnf_path, &lrat_path)?;
    Ok((cnf_path, lrat_path, stats, elapsed_ms))
}

/// Checks if a comparator list contains any consecutive identical pair or trivial adjacent no-op.
pub fn is_valid_non_trivial_window(n: usize, prefix: &[Comparator], window: &[Comparator]) -> bool {
    if window.is_empty() {
        return false;
    }
    let layers = crate::network::compute_layers(n, window);
    // No duplicate comparator in consecutive layers touching the same two wires.
    let mut last_comp_on_wire: Vec<Option<(usize, Comparator)>> = vec![None; n];
    for (li, layer) in layers.iter().enumerate() {
        for &c in layer {
            let i = c.i as usize;
            let j = c.j as usize;
            if let (Some((_, ci)), Some((_, cj))) = (last_comp_on_wire[i], last_comp_on_wire[j])
                && ci == c
                && cj == c
            {
                return false;
            }
            last_comp_on_wire[i] = Some((li, c));
            last_comp_on_wire[j] = Some((li, c));
        }
    }
    // Check no comparator in layer 0 is dead under O(P).
    if n <= crate::network::MAX_BITSET_N && !layers.is_empty() {
        let op = crate::network::output_bitset_of_comparators(n, prefix);
        for &c in &layers[0] {
            let mut fires = false;
            for (word_idx, &word) in op.bits.iter().enumerate() {
                let mut w = word;
                let base = (word_idx as u32) << 6;
                while w != 0 {
                    let bit = w.trailing_zeros();
                    let v = base | bit;
                    if ((v >> c.i) & 1) == 1 && ((v >> c.j) & 1) == 0 {
                        fires = true;
                        break;
                    }
                    w &= w - 1;
                }
                if fires {
                    break;
                }
            }
            if !fires {
                return false;
            }
        }
    }
    true
}
