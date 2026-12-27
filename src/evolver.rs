//! Multi-threaded SorterHunter-style evolutionary / simulated-annealing /
//! iterated-local-search engine for sorting networks.
//!
//! Uses a bit-sliced CEGAR-style active failing-vector cache for ultra-fast
//! mutation evaluation (>100k moves/sec per thread on N=14..20), backing every
//! candidate solution with an exhaustive `2^n` SWAR verification pass.

use crate::network::{
    Comparator, MAX_SWAR_N, Network, compute_depth,
};
use crate::verifier::{
    collect_failing_inputs_diverse, count_unsorted_swar, verify_l0_reduced_and_find_dead,
    verify_slice_fast,
};
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

/// Thread-safe callback invoked with each deduplicated, exhaustively verified fresh network.
pub type NetworkSink = Arc<dyn Fn(Network) + Send + Sync>;

/// Cache-line padded wrapper to prevent false sharing across cores/CCDs.
#[repr(align(64))]
struct Aligned<T>(T);

/// Fast zero-allocation ASAP depth computation for `n <= MAX_SWAR_N`.
#[inline]
fn compute_depth_fast(n: usize, comparators: &[Comparator]) -> usize {
    if comparators.is_empty() {
        return 0;
    }
    if n > MAX_SWAR_N {
        return compute_depth(n, comparators);
    }
    let mut wire_ready = [0u16; MAX_SWAR_N];
    let mut max_depth = 0u16;
    for &c in comparators {
        let i = c.i as usize;
        let j = c.j as usize;
        let d = wire_ready[i].max(wire_ready[j]) + 1;
        wire_ready[i] = d;
        wire_ready[j] = d;
        if d > max_depth {
            max_depth = d;
        }
    }
    max_depth as usize
}

/// Builds a pruned comparator `Vec` from a completed `ever_swapped` mask.
#[inline]
fn build_pruned_vec(comps: &[Comparator], ever_swapped: &[bool]) -> Vec<Comparator> {
    let mut out = Vec::with_capacity(comps.len());
    for (k, &c) in comps.iter().enumerate() {
        if ever_swapped[k] {
            out.push(c);
        }
    }
    out
}

/// Runs `verify_l0_reduced_and_find_dead` using a stack mask for `comps.len() <= 256`.
#[inline]
fn verify_and_prune_l0(n: usize, comps: &[Comparator]) -> Result<Vec<Comparator>, u32> {
    if comps.len() <= 256 {
        let mut stack_swapped = [false; 256];
        let slice = &mut stack_swapped[..comps.len()];
        match verify_l0_reduced_and_find_dead(n, comps, slice) {
            None => Ok(build_pruned_vec(comps, slice)),
            Some(ce) => Err(ce),
        }
    } else {
        let mut heap_swapped = vec![false; comps.len()];
        match verify_l0_reduced_and_find_dead(n, comps, &mut heap_swapped) {
            None => Ok(build_pruned_vec(comps, &heap_swapped)),
            Some(ce) => Err(ce),
        }
    }
}

/// Fast deterministic SplitMix64 + Xoshiro256** PRNG (zero external deps).
#[derive(Clone)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    pub fn from_seed(seed: u64) -> Self {
        let mut z = seed;
        let mut next = || {
            z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut x = z;
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            x ^ (x >> 31)
        };
        Self {
            s: [next(), next(), next(), next()],
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let res = (self.s[1].wrapping_mul(5)).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        res
    }

    #[inline]
    pub fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        ((self.next_u64() as u128 * bound as u128) >> 64) as usize
    }

    #[inline]
    pub fn gen_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }

    #[inline]
    pub fn random_comparator(&mut self, n: usize) -> Comparator {
        let a = self.gen_range(n);
        let mut b = self.gen_range(n - 1);
        if b >= a {
            b += 1;
        }
        Comparator::new(a as u8, b as u8)
    }
}

/// Configuration for the evolutionary / simulated-annealing engine.
#[derive(Clone, Debug)]
pub struct EvolverConfig {
    pub n: usize,
    pub target_size: usize,
    pub max_depth: Option<usize>,
    pub threads: usize,
    pub steps_per_restart: usize,
    pub max_restarts: usize,
    pub time_limit_secs: f64,
    pub seed: u64,
    pub initial_temp: f64,
    pub final_temp: f64,
    pub cache_blocks: usize,
    pub diversity_pool_max: usize,
    pub keep_prefix_len: usize,
    pub use_adjacent_inversions: bool,
    pub dual_symmetric_prob: f64,
    pub prune_valid: bool,
    pub stop_on_first_valid: bool,
    pub perturb_strength: usize,
    /// When `true` in `sorter_hunter_walk`, mutates self-dual orbits `{(i,j), (n-1-j, n-1-i)}`
    /// together so every candidate remains strictly self-dual.
    pub self_dual_only: bool,
}

impl Default for EvolverConfig {
    fn default() -> Self {
        Self {
            n: 14,
            target_size: 51,
            max_depth: None,
            threads: 4,
            steps_per_restart: 200_000,
            max_restarts: 10_000,
            time_limit_secs: 10.0,
            seed: 42,
            initial_temp: 8.0,
            final_temp: 0.05,
            cache_blocks: 16, // 16 * 64 = 1024 active bit-sliced vectors
            diversity_pool_max: 64,
            keep_prefix_len: 0,
            use_adjacent_inversions: true,
            dual_symmetric_prob: 0.12,
            prune_valid: true,
            stop_on_first_valid: false,
            perturb_strength: 6,
            self_dual_only: false,
        }
    }
}

/// Telemetry reported by an evolver run.
#[derive(Clone, Debug, Default)]
pub struct EvolverStats {
    pub total_steps: u64,
    pub restarts: usize,
    pub cache_zero_hits: u64,
    pub full_verifies: u64,
    pub valid_found: usize,
    pub distinct_valid: usize,
    pub best_size: usize,
    pub best_depth: usize,
    pub best_error: u64,
    pub elapsed_secs: f64,
}

/// Output of an evolver or diversification run.
#[derive(Clone, Debug)]
pub struct EvolverResult {
    pub best: Option<Network>,
    pub pool: Vec<Network>,
    pub stats: EvolverStats,
}

/// Bit-sliced active vector cache for O(len * blocks) fitness evaluation.
///
/// Uses block-major layout `planes[blk][wire]` (256 bytes per block, 4 KiB for 16 blocks)
/// for L1d residency and O(n) incremental single-lane updates.
struct VectorCache {
    n: usize,
    blocks: usize,
    planes: Vec<[u64; MAX_SWAR_N]>,
    vectors: Vec<u32>,
    write_cursor: usize,
}

impl VectorCache {
    fn new(n: usize, blocks: usize, rng: &mut Rng) -> Self {
        let b = blocks.max(1);
        let cap = b * 64;
        let mut vectors = Vec::with_capacity(cap);
        let mid = n / 2;
        for idx in 0..cap {
            let v = if n <= 10 && idx < (1usize << n) {
                idx as u32
            } else if idx % 3 == 0 {
                let target_w = (mid + rng.gen_range(3)).saturating_sub(1).clamp(1, n - 1);
                random_vector_weight(n, target_w, rng)
            } else if idx % 3 == 1 {
                let r = rng.next_u64() as u32;
                r & ((1u32 << n) - 1)
            } else {
                let mut x = 0u32;
                for k in 0..n {
                    if (k + idx) % 2 == 0 {
                        x |= 1u32 << k;
                    }
                }
                let flips = 1 + rng.gen_range(3);
                for _ in 0..flips {
                    x ^= 1u32 << rng.gen_range(n);
                }
                x
            };
            vectors.push(v);
        }
        let mut cache = Self {
            n,
            blocks: b,
            planes: vec![[0u64; MAX_SWAR_N]; b],
            vectors,
            write_cursor: 0,
        };
        cache.rebuild_planes();
        cache
    }

    fn rebuild_planes(&mut self) {
        for blk_planes in &mut self.planes {
            *blk_planes = [0u64; MAX_SWAR_N];
        }
        for (idx, &v) in self.vectors.iter().enumerate() {
            let blk = idx >> 6;
            let lane = 1u64 << (idx & 63);
            let mut x = v;
            while x != 0 {
                let w = x.trailing_zeros() as usize;
                if w < self.n {
                    self.planes[blk][w] |= lane;
                }
                x &= x - 1;
            }
        }
    }

    #[inline]
    fn set_lane(&mut self, idx: usize, v: u32) {
        let blk = idx >> 6;
        let bit = idx & 63;
        let clear = !(1u64 << bit);
        let plane = &mut self.planes[blk];
        for w in 0..self.n {
            let v_bit = ((v >> w) & 1) as u64;
            plane[w] = (plane[w] & clear) | (v_bit << bit);
        }
        self.vectors[idx] = v;
    }

    fn inject_batch(&mut self, examples: &[u32]) {
        if examples.is_empty() {
            return;
        }
        let cap = self.vectors.len();
        for &v in examples {
            let idx = self.write_cursor;
            self.set_lane(idx, v);
            self.write_cursor = (idx + 1) % cap;
        }
    }

    /// Evaluates comparator list against cached bit-sliced vectors.
    ///
    /// Returns `(unsorted_vectors, weighted_error)`.
    #[inline]
    fn eval(&self, comps: &[Comparator], use_inversions: bool) -> (u64, u64) {
        let n = self.n;
        let mut unsorted = 0u64;
        let mut err = 0u64;

        for blk in 0..self.blocks {
            let mut wires = self.planes[blk];
            for &c in comps {
                let i = c.i as usize;
                let j = c.j as usize;
                let a = wires[i];
                let d = wires[j];
                wires[i] = a & d;
                wires[j] = a | d;
            }
            let mut bad = 0u64;
            if use_inversions {
                for k in 0..(n - 1) {
                    let inv = wires[k] & !wires[k + 1];
                    bad |= inv;
                    err += inv.count_ones() as u64;
                }
                unsorted += bad.count_ones() as u64;
            } else {
                for k in 0..(n - 1) {
                    bad |= wires[k] & !wires[k + 1];
                }
                let cnt = bad.count_ones() as u64;
                unsorted += cnt;
                err += cnt;
            }
        }
        (unsorted, err)
    }
}

#[inline]
fn random_vector_weight(n: usize, weight: usize, rng: &mut Rng) -> u32 {
    let mut x = 0u32;
    let mut set = 0usize;
    while set < weight {
        let bit = rng.gen_range(n);
        let mask = 1u32 << bit;
        if (x & mask) == 0 {
            x |= mask;
            set += 1;
        }
    }
    x
}

/// Generates a random network starting with a maximal disjoint first layer (Parberry-style).
pub fn random_network_with_first_layer(n: usize, size: usize, rng: &mut Rng) -> Vec<Comparator> {
    let mut comps = Vec::with_capacity(size);
    let mut wires: Vec<u8> = (0..n as u8).collect();
    for i in (1..n).rev() {
        let j = rng.gen_range(i + 1);
        wires.swap(i, j);
    }
    let first_layer_pairs = n / 2;
    for k in 0..first_layer_pairs {
        if comps.len() >= size {
            break;
        }
        comps.push(Comparator::new(wires[2 * k], wires[2 * k + 1]));
    }
    while comps.len() < size {
        comps.push(rng.random_comparator(n));
    }
    comps
}

/// Applies one SorterHunter-style mutation to `comps` in place (leaving indices `< prefix_len` fixed).
///
/// Returns an undo description so rejected moves are reverted in O(1) without cloning!
enum UndoOp {
    Replace { idx: usize, old: Comparator },
    Swap { a: usize, b: usize },
    Move { from: usize, to: usize },
    ReplaceTwo { i1: usize, o1: Comparator, i2: usize, o2: Comparator },
    WireSwap { cut: usize, w1: u8, w2: u8 },
}

#[inline]
fn swap_wires_in_tail(comps: &mut [Comparator], w1: u8, w2: u8) {
    for c in comps {
        let ni = if c.i == w1 { w2 } else if c.i == w2 { w1 } else { c.i };
        let nj = if c.j == w1 { w2 } else if c.j == w2 { w1 } else { c.j };
        *c = Comparator::new(ni, nj);
    }
}

impl UndoOp {
    #[inline]
    fn revert(self, comps: &mut Vec<Comparator>) {
        match self {
            UndoOp::Replace { idx, old } => comps[idx] = old,
            UndoOp::Swap { a, b } => comps.swap(a, b),
            UndoOp::Move { from, to } => {
                let c = comps.remove(to);
                comps.insert(from, c);
            }
            UndoOp::ReplaceTwo { i1, o1, i2, o2 } => {
                comps[i1] = o1;
                comps[i2] = o2;
            }
            UndoOp::WireSwap { cut, w1, w2 } => {
                swap_wires_in_tail(&mut comps[cut..], w1, w2);
            }
        }
    }
}

fn mutate(
    comps: &mut Vec<Comparator>,
    n: usize,
    prefix_len: usize,
    dual_prob: f64,
    rng: &mut Rng,
) -> Option<UndoOp> {
    let len = comps.len();
    if len <= prefix_len {
        return None;
    }
    let span = len - prefix_len;
    let roll = rng.gen_f64();

    if roll < dual_prob && span >= 2 {
        // Dual-symmetric double rewire: nudge a pair symmetrically.
        let i1 = prefix_len + rng.gen_range(span);
        let mut i2 = prefix_len + rng.gen_range(span - 1);
        if i2 >= i1 {
            i2 += 1;
        }
        let o1 = comps[i1];
        let o2 = comps[i2];
        let new1 = rng.random_comparator(n);
        let new2 = new1.reverse_wires(n);
        if new1 == new2 {
            comps[i1] = new1;
            return Some(UndoOp::Replace { idx: i1, old: o1 });
        }
        comps[i1] = new1;
        comps[i2] = new2;
        return Some(UndoOp::ReplaceTwo { i1, o1, i2, o2 });
    }

    let op = rng.gen_range(100);
    if op < 45 {
        // Rewire one endpoint (finest local move).
        let idx = prefix_len + rng.gen_range(span);
        let old = comps[idx];
        let mut other = rng.gen_range(n - 2);
        let (a, b) = (old.i as usize, old.j as usize);
        if other >= a {
            other += 1;
        }
        if other >= b {
            other += 1;
        }
        let keep_first = (rng.next_u64() & 1) == 0;
        let new_c = if keep_first {
            Comparator::new(old.i, other as u8)
        } else {
            Comparator::new(other as u8, old.j)
        };
        comps[idx] = new_c;
        Some(UndoOp::Replace { idx, old })
    } else if op < 65 {
        // Swap two comparators (especially nearby pairs).
        if span < 2 {
            return None;
        }
        let a = prefix_len + rng.gen_range(span);
        let b = if rng.gen_range(2) == 0 && span > 4 {
            let delta = 1 + rng.gen_range(8.min(span - 1));
            if a + delta < len {
                a + delta
            } else if a >= prefix_len + delta {
                a - delta
            } else {
                let mut r = prefix_len + rng.gen_range(span - 1);
                if r >= a {
                    r += 1;
                }
                r
            }
        } else {
            let mut b = prefix_len + rng.gen_range(span - 1);
            if b >= a {
                b += 1;
            }
            b
        };
        comps.swap(a, b);
        Some(UndoOp::Swap { a, b })
    } else if op < 80 {
        // Move comparator (relocate within sequence).
        if span < 2 {
            return None;
        }
        let from = prefix_len + rng.gen_range(span);
        let mut to = prefix_len + rng.gen_range(span - 1);
        if to >= from {
            to += 1;
        }
        let c = comps.remove(from);
        comps.insert(to, c);
        Some(UndoOp::Move { from, to })
    } else if op < 90 {
        // Full random replacement of one comparator.
        let idx = prefix_len + rng.gen_range(span);
        let old = comps[idx];
        comps[idx] = rng.random_comparator(n);
        Some(UndoOp::Replace { idx, old })
    } else if op < 95 && span >= 2 {
        // Cross I/O lines of two comparators: (a,b),(c,d) -> (a,d),(c,b).
        let i1 = prefix_len + rng.gen_range(span);
        let mut i2 = prefix_len + rng.gen_range(span - 1);
        if i2 >= i1 {
            i2 += 1;
        }
        let o1 = comps[i1];
        let o2 = comps[i2];
        if o1.i == o2.j || o2.i == o1.j {
            return None;
        }
        comps[i1] = Comparator::new(o1.i, o2.j);
        comps[i2] = Comparator::new(o2.i, o1.j);
        Some(UndoOp::ReplaceTwo { i1, o1, i2, o2 })
    } else if op < 98 && span >= 2 {
        // Swap two adjacent intersecting comparators (disjoint swaps are no-ops).
        let start = prefix_len + rng.gen_range(span - 1);
        for k in start..(len - 1) {
            if !comps[k].disjoint(comps[k + 1]) {
                comps.swap(k, k + 1);
                return Some(UndoOp::Swap { a: k, b: k + 1 });
            }
        }
        None
    } else {
        // Suffix wire-swap (prefix-swap style move): permute two wires on tail after `cut`.
        let cut = prefix_len + rng.gen_range(span);
        let w1 = rng.gen_range(n) as u8;
        let mut w2 = rng.gen_range(n - 1) as u8;
        if w2 >= w1 {
            w2 += 1;
        }
        swap_wires_in_tail(&mut comps[cut..], w1, w2);
        Some(UndoOp::WireSwap { cut, w1, w2 })
    }
}

/// Perturbs a comparator list with `strength` random edits (used for ILS diversification).
fn perturb(comps: &mut Vec<Comparator>, n: usize, prefix_len: usize, strength: usize, rng: &mut Rng) {
    for _ in 0..strength {
        let _ = mutate(comps, n, prefix_len, 0.0, rng);
    }
}

struct SharedState {
    stop: Aligned<AtomicBool>,
    pool_full: Aligned<AtomicBool>,
    best_size_seen: Aligned<AtomicUsize>,
    total_steps: Aligned<AtomicU64>,
    restarts: Aligned<AtomicUsize>,
    cache_zero_hits: Aligned<AtomicU64>,
    full_verifies: Aligned<AtomicU64>,
    valid_found: Aligned<AtomicUsize>,
    best_error: Aligned<AtomicU64>,
    pool_keys: Mutex<(HashSet<u64>, Vec<Network>, Option<Network>)>,
}

impl SharedState {
    fn new(initial_best_error: u64, initial_best_size: usize) -> Self {
        Self {
            stop: Aligned(AtomicBool::new(false)),
            pool_full: Aligned(AtomicBool::new(false)),
            best_size_seen: Aligned(AtomicUsize::new(initial_best_size)),
            total_steps: Aligned(AtomicU64::new(0)),
            restarts: Aligned(AtomicUsize::new(0)),
            cache_zero_hits: Aligned(AtomicU64::new(0)),
            full_verifies: Aligned(AtomicU64::new(0)),
            valid_found: Aligned(AtomicUsize::new(0)),
            best_error: Aligned(AtomicU64::new(initial_best_error)),
            pool_keys: Mutex::new((HashSet::new(), Vec::new(), None)),
        }
    }

    #[inline]
    fn should_stop(&self, ext_stop: &Option<Arc<AtomicBool>>) -> bool {
        self.stop.0.load(Ordering::Relaxed)
            || ext_stop.as_ref().is_some_and(|f| f.load(Ordering::Relaxed))
    }
}

/// Runs multi-threaded simulated annealing / iterated local search.
pub fn run_evolver(config: &EvolverConfig, seeds: &[Network]) -> EvolverResult {
    run_evolver_with_control(config, seeds, None, None)
}

/// Runs multi-threaded simulated annealing / iterated local search with optional external
/// stop signal and streaming [`NetworkSink`] for deduplicated fresh valid networks.
pub fn run_evolver_with_control(
    config: &EvolverConfig,
    seeds: &[Network],
    stop_flag: Option<Arc<AtomicBool>>,
    sink: Option<NetworkSink>,
) -> EvolverResult {
    assert!(config.n >= 2 && config.n <= MAX_SWAR_N);
    let threads = config.threads.max(1);
    let deadline = Instant::now() + Duration::from_secs_f64(config.time_limit_secs.max(0.01));
    let start_time = Instant::now();

    let shared = Arc::new(SharedState::new(u64::MAX, usize::MAX));
    let seeds_owned: Vec<Network> = seeds.to_vec();

    thread::scope(|scope| {
        for tid in 0..threads {
            let shared = Arc::clone(&shared);
            let cfg = config.clone();
            let seeds_ref = &seeds_owned;
            let ext_stop = stop_flag.clone();
            let sink_cb = sink.clone();
            scope.spawn(move || {
                let mut rng = Rng::from_seed(cfg.seed ^ ((tid as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)));
                let mut cache = VectorCache::new(cfg.n, cfg.cache_blocks, &mut rng);
                let log_ratio = (cfg.final_temp / cfg.initial_temp.max(1e-9)).max(1e-9).ln();
                let mut local_steps = 0u64;

                loop {
                    if shared.should_stop(&ext_stop) || Instant::now() >= deadline {
                        break;
                    }
                    let r_idx = shared.restarts.0.fetch_add(1, Ordering::Relaxed);
                    if r_idx >= cfg.max_restarts {
                        break;
                    }

                    let mut cur = if !seeds_ref.is_empty() {
                        let base = &seeds_ref[rng.gen_range(seeds_ref.len())];
                        let mut c = base.comparators.clone();
                        if (rng.next_u64() & 1) == 1 {
                            for comp in &mut c {
                                *comp = comp.reverse_wires(cfg.n);
                            }
                        }
                        if c.len() > cfg.target_size {
                            while c.len() > cfg.target_size {
                                let lo = cfg.keep_prefix_len.min(c.len().saturating_sub(1));
                                let idx = lo + rng.gen_range(c.len() - lo);
                                c.remove(idx);
                            }
                        } else {
                            while c.len() < cfg.target_size {
                                let idx = cfg.keep_prefix_len + rng.gen_range((c.len() - cfg.keep_prefix_len) + 1);
                                c.insert(idx, rng.random_comparator(cfg.n));
                            }
                        }
                        if cfg.perturb_strength > 0 {
                            perturb(&mut c, cfg.n, cfg.keep_prefix_len, cfg.perturb_strength, &mut rng);
                        }
                        c
                    } else {
                        random_network_with_first_layer(cfg.n, cfg.target_size, &mut rng)
                    };

                    let (_, cur_err) = cache.eval(&cur, cfg.use_adjacent_inversions);
                    let mut cur_depth = compute_depth_fast(cfg.n, &cur);
                    let depth_penalty = |d: usize| -> f64 {
                        match cfg.max_depth {
                            Some(md) if d > md => (d - md) as f64 * 6.0,
                            _ => 0.0,
                        }
                    };
                    let mut cur_score = cur_err as f64 + depth_penalty(cur_depth);

                    let steps = cfg.steps_per_restart.max(1);
                    let mut inv_temp = 1.0 / cfg.initial_temp.max(1e-9);
                    for step in 0..steps {
                        if step & 63 == 0 {
                            let frac = step as f64 / steps as f64;
                            let temp = cfg.initial_temp * (log_ratio * frac).exp();
                            inv_temp = 1.0 / temp.max(1e-9);
                        }
                        if step & 8191 == 0 {
                            if shared.should_stop(&ext_stop) || Instant::now() >= deadline {
                                break;
                            }
                            shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
                            local_steps = 0;
                        }
                        local_steps += 1;

                        let Some(undo) = mutate(&mut cur, cfg.n, cfg.keep_prefix_len, cfg.dual_symmetric_prob, &mut rng) else {
                            continue;
                        };
                        let (new_unsorted, new_err) = cache.eval(&cur, cfg.use_adjacent_inversions);
                        let new_depth = if cfg.max_depth.is_some() {
                            compute_depth_fast(cfg.n, &cur)
                        } else {
                            cur_depth
                        };
                        let new_score = new_err as f64 + depth_penalty(new_depth);
                        let delta = new_score - cur_score;

                        let accept = delta <= 0.0 || {
                            let arg = -delta * inv_temp;
                            arg > -20.0 && rng.gen_f64() < arg.exp()
                        };
                        if accept {
                            cur_depth = new_depth;
                            cur_score = new_score;

                            if new_unsorted == 0 {
                                shared.cache_zero_hits.0.fetch_add(1, Ordering::Relaxed);
                                shared.full_verifies.0.fetch_add(1, Ordering::Relaxed);
                                let ver = if cfg.prune_valid {
                                    verify_and_prune_l0(cfg.n, &cur)
                                } else {
                                    crate::verifier::verify_l0_reduced_or_ce(cfg.n, &cur)
                                        .map_or_else(|| Ok(cur.clone()), Err)
                                };
                                match ver {
                                    Ok(pruned_comps) => {
                                        let candidate_net = Network::new(cfg.n, pruned_comps);
                                        let d = candidate_net.depth();
                                        let depth_ok = cfg.max_depth.map_or(true, |md| d <= md);
                                        if depth_ok {
                                            shared.valid_found.0.fetch_add(1, Ordering::Relaxed);
                                            let key = candidate_net.diversity_key();
                                            let mut emit_net = None;
                                            {
                                                let mut guard = shared.pool_keys.lock().unwrap();
                                                let (ref mut keys, ref mut pool, ref mut best) = *guard;
                                                let is_better = match best {
                                                    None => true,
                                                    Some(b) => {
                                                        candidate_net.size() < b.size()
                                                            || (candidate_net.size() == b.size() && d < b.depth())
                                                    }
                                                };
                                                if is_better {
                                                    debug_assert!(verify_slice_fast(cfg.n, &candidate_net.comparators));
                                                    shared.best_size_seen.0.fetch_min(candidate_net.size(), Ordering::Relaxed);
                                                    *best = Some(candidate_net.clone());
                                                    shared.best_error.0.store(0, Ordering::Relaxed);
                                                }
                                                if keys.insert(key) && pool.len() < cfg.diversity_pool_max {
                                                    if sink_cb.is_some() {
                                                        emit_net = Some(candidate_net.clone());
                                                    }
                                                    pool.push(candidate_net);
                                                    if pool.len() >= cfg.diversity_pool_max {
                                                        shared.pool_full.0.store(true, Ordering::Relaxed);
                                                    }
                                                }
                                                if cfg.stop_on_first_valid {
                                                    shared.stop.0.store(true, Ordering::Relaxed);
                                                }
                                            }
                                            if let (Some(cb), Some(net)) = (&sink_cb, emit_net) {
                                                cb(net);
                                            }

                                            if cfg.stop_on_first_valid {
                                                break;
                                            }
                                            perturb(&mut cur, cfg.n, cfg.keep_prefix_len, cfg.perturb_strength.max(4), &mut rng);
                                            let (_, e) = cache.eval(&cur, cfg.use_adjacent_inversions);
                                            cur_depth = compute_depth_fast(cfg.n, &cur);
                                            cur_score = e as f64 + depth_penalty(cur_depth);
                                        }
                                    }
                                    Err(ce0) => {
                                        let mut ce = collect_failing_inputs_diverse(cfg.n, &cur, 32);
                                        if ce.is_empty() {
                                            ce.push(ce0);
                                        }
                                        cache.inject_batch(&ce);
                                        let (_, e) = cache.eval(&cur, cfg.use_adjacent_inversions);
                                        cur_score = e as f64 + depth_penalty(cur_depth);
                                        let prev = shared.best_error.0.load(Ordering::Relaxed);
                                        if prev > 0 {
                                            let exact = count_unsorted_swar(cfg.n, &cur);
                                            shared.best_error.0.fetch_min(exact, Ordering::Relaxed);
                                        }
                                    }
                                }
                            } else {
                                let prev = shared.best_error.0.load(Ordering::Relaxed);
                                if new_unsorted < prev && new_unsorted <= 32 {
                                    let exact = count_unsorted_swar(cfg.n, &cur);
                                    shared.best_error.0.fetch_min(exact, Ordering::Relaxed);
                                }
                            }
                        } else {
                            undo.revert(&mut cur);
                        }
                    }
                }
                shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
            });
        }
    });

    let elapsed_secs = start_time.elapsed().as_secs_f64();
    let guard = shared.pool_keys.lock().unwrap();
    let (_, ref pool, ref best) = *guard;
    let best_out = best.clone();
    let mut pool_out = pool.clone();
    pool_out.sort_by_key(|net| (net.size(), net.depth()));

    let (best_size, best_depth, best_error) = if let Some(ref b) = best_out {
        (b.size(), b.depth(), 0)
    } else {
        (config.target_size, config.max_depth.unwrap_or(0), shared.best_error.0.load(Ordering::Relaxed))
    };

    EvolverResult {
        best: best_out,
        pool: pool_out,
        stats: EvolverStats {
            total_steps: shared.total_steps.0.load(Ordering::Relaxed),
            restarts: shared.restarts.0.load(Ordering::Relaxed),
            cache_zero_hits: shared.cache_zero_hits.0.load(Ordering::Relaxed),
            full_verifies: shared.full_verifies.0.load(Ordering::Relaxed),
            valid_found: shared.valid_found.0.load(Ordering::Relaxed),
            distinct_valid: pool.len(),
            best_size,
            best_depth,
            best_error,
            elapsed_secs,
        },
    }
}

/// Generates a diverse pool of distinct valid networks at `seed.size()` (or `config.target_size`).
///
/// Deduplicates by duality-invariant canonical structural fingerprint.
pub fn diversify_pool(seeds: &[Network], config: &EvolverConfig) -> EvolverResult {
    let mut cfg = config.clone();
    cfg.stop_on_first_valid = false;
    let mut res = run_evolver(&cfg, seeds);

    // Ensure seeds themselves (if matching size/depth) are also represented cleanly.
    let mut seen: HashSet<u64> = res.pool.iter().map(Network::diversity_key).collect();
    for s in seeds {
        if s.size() == cfg.target_size
            && cfg.max_depth.map_or(true, |md| s.depth() <= md)
            && seen.insert(s.diversity_key())
            && res.pool.len() < cfg.diversity_pool_max
        {
            res.pool.push(s.clone());
        }
    }
    res.stats.distinct_valid = res.pool.len();
    res
}

/// Fast-rejecting bit-sliced bubbling cache for strict validity-accepting SorterHunter walks.
///
/// Uses block-major layout `planes[blk][wire]` (256 bytes/block, L1d-resident), O(n) single-lane
/// swaps (zero full rebuilds), and a sticky 64-lane hot ring in block 0 so new failing witnesses
/// do not evict the hottest prior counterexample.
struct BubbleCache {
    n: usize,
    blocks: usize,
    planes: Vec<[u64; MAX_SWAR_N]>,
    vectors: Vec<u32>,
    hot_cursor: usize,
    evict_cursor: usize,
}

impl BubbleCache {
    fn new(n: usize, blocks: usize, rng: &mut Rng) -> Self {
        let b = blocks.max(1);
        let cap = b * 64;
        let mid = n / 2;
        let mut vectors = Vec::with_capacity(cap);
        for idx in 0..cap {
            let v = if idx % 2 == 0 {
                let target_w = (mid + rng.gen_range(3)).saturating_sub(1).clamp(1, n - 1);
                random_vector_weight(n, target_w, rng)
            } else {
                (rng.next_u64() as u32) & ((1u32 << n) - 1)
            };
            vectors.push(v);
        }
        let mut bc = Self {
            n,
            blocks: b,
            planes: vec![[0u64; MAX_SWAR_N]; b],
            vectors,
            hot_cursor: 0,
            evict_cursor: if b > 1 { 64 } else { 0 },
        };
        bc.rebuild();
        bc
    }

    fn rebuild(&mut self) {
        for blk_planes in &mut self.planes {
            *blk_planes = [0u64; MAX_SWAR_N];
        }
        for (idx, &v) in self.vectors.iter().enumerate() {
            let blk = idx >> 6;
            let lane = 1u64 << (idx & 63);
            let mut x = v;
            while x != 0 {
                let w = x.trailing_zeros() as usize;
                if w < self.n {
                    self.planes[blk][w] |= lane;
                }
                x &= x - 1;
            }
        }
    }

    #[inline]
    fn set_lane(&mut self, idx: usize, v: u32) {
        let blk = idx >> 6;
        let bit = idx & 63;
        let clear = !(1u64 << bit);
        let plane = &mut self.planes[blk];
        for w in 0..self.n {
            let v_bit = ((v >> w) & 1) as u64;
            plane[w] = (plane[w] & clear) | (v_bit << bit);
        }
        self.vectors[idx] = v;
    }

    #[inline]
    fn bubble_to_front(&mut self, idx: usize) {
        let dst = idx >> 1;
        if dst == idx {
            return;
        }
        let a = self.vectors[idx];
        let b = self.vectors[dst];
        self.set_lane(idx, b);
        self.set_lane(dst, a);
    }

    /// Inserts `v` into block 0's rotating 64-lane hot ring, demoting the displaced lane
    /// into the outer ring (`64..cap`) instead of immediately evicting it.
    #[inline]
    fn insert_front(&mut self, v: u32) {
        let hot = self.hot_cursor;
        let old_hot = self.vectors[hot];
        self.set_lane(hot, v);
        self.hot_cursor = (hot + 1) & 63;
        let cap = self.vectors.len();
        if cap > 64 {
            let ev = self.evict_cursor;
            self.set_lane(ev, old_hot);
            let next_ev = ev + 1;
            self.evict_cursor = if next_ev >= cap { 64 } else { next_ev };
        }
    }

    /// Returns `true` if ALL cached vectors sort; on failure bubbles the failing vector closer
    /// to slot 0 in O(n) so subsequent bad mutants fail on the very first 64-bit word.
    #[inline]
    fn passes_or_bubble(&mut self, comps: &[Comparator]) -> bool {
        let n = self.n;
        for blk in 0..self.blocks {
            let mut wires = self.planes[blk];
            for &c in comps {
                let i = c.i as usize;
                let j = c.j as usize;
                let a = wires[i];
                let d = wires[j];
                wires[i] = a & d;
                wires[j] = a | d;
            }
            let mut bad = 0u64;
            for k in 0..(n - 1) {
                bad |= wires[k] & !wires[k + 1];
            }
            if bad != 0 {
                if blk > 0 {
                    let lane = bad.trailing_zeros() as usize;
                    self.bubble_to_front((blk << 6) | lane);
                }
                return false;
            }
        }
        true
    }
}

/// Extracts canonical self-dual comparator orbits from a network's ASAP layers.
///
/// For each layer, keeps `min(c, dual(c))` once for every pair (plus center gates `c == dual(c)`).
/// When `expand_orbits(n, &orbits)` is called, every non-center comparator is paired with its dual.
fn extract_self_dual_orbits(net: &Network) -> Vec<Comparator> {
    let mut orbits = Vec::new();
    for layer in net.layers() {
        let mut seen = HashSet::new();
        let mut layer_orbits = Vec::new();
        for c in layer {
            let d = c.reverse_wires(net.n);
            let rep = if c <= d { c } else { d };
            if seen.insert(rep) {
                layer_orbits.push(rep);
            }
        }
        layer_orbits.sort();
        orbits.extend(layer_orbits);
    }
    orbits
}

/// Expands a list of self-dual orbit representatives into `out` (reusing allocation).
#[inline]
fn expand_self_dual_orbits_into(n: usize, orbits: &[Comparator], out: &mut Vec<Comparator>) {
    out.clear();
    for &c in orbits {
        out.push(c);
        let d = c.reverse_wires(n);
        if d != c {
            out.push(d);
        }
    }
}

/// Expands a list of self-dual orbit representatives into a concrete comparator list.
fn expand_self_dual_orbits(n: usize, orbits: &[Comparator]) -> Vec<Comparator> {
    let mut out = Vec::with_capacity(orbits.len() * 2);
    expand_self_dual_orbits_into(n, orbits, &mut out);
    out
}

/// Returns `true` iff `c` and `dual(c)` do not share the odd center wire asymmetrically.
#[inline]
fn is_valid_self_dual_orbit(n: usize, c: Comparator) -> bool {
    let d = c.reverse_wires(n);
    c == d || c.disjoint(d)
}

#[inline]
fn random_self_dual_orbit(n: usize, rng: &mut Rng) -> Comparator {
    loop {
        let c = rng.random_comparator(n);
        if is_valid_self_dual_orbit(n, c) {
            let d = c.reverse_wires(n);
            return if c <= d { c } else { d };
        }
    }
}

/// Multi-threaded self-dual SorterHunter walk mutating dual pairs `{(i,j), (n-1-j, n-1-i)}`
/// together.
///
/// Cuts the topology search space roughly in half for even `N` (e.g. `N=14, 16, 18, 20`)
/// and preserves center-gate symmetry for odd `N`.
fn sorter_hunter_self_dual_walk(
    seeds: &[Network],
    config: &EvolverConfig,
    escape_slack: usize,
    stop_flag: Option<Arc<AtomicBool>>,
    sink: Option<NetworkSink>,
) -> EvolverResult {
    let threads = config.threads.max(1);
    let deadline = Instant::now() + Duration::from_secs_f64(config.time_limit_secs.max(0.01));
    let start_time = Instant::now();
    let max_size_cap = config.target_size + escape_slack;

    let shared = Arc::new(SharedState::new(0, usize::MAX));

    let mut orbit_seeds: Vec<Vec<Comparator>> = Vec::new();
    {
        let mut guard = shared.pool_keys.lock().unwrap();
        let (ref mut keys, ref mut pool, ref mut best) = *guard;
        for s in seeds {
            let orbits = extract_self_dual_orbits(s);
            let expanded = expand_self_dual_orbits(config.n, &orbits);
            if verify_slice_fast(config.n, &expanded) {
                let net = Network::new(config.n, expanded);
                let d = net.depth();
                let is_better = match best {
                    None => true,
                    Some(b) => net.size() < b.size() || (net.size() == b.size() && d < b.depth()),
                };
                if is_better {
                    shared.best_size_seen.0.fetch_min(net.size(), Ordering::Relaxed);
                    *best = Some(net.clone());
                }
                if keys.insert(net.diversity_key()) && pool.len() < config.diversity_pool_max {
                    pool.push(net);
                    if pool.len() >= config.diversity_pool_max {
                        shared.pool_full.0.store(true, Ordering::Relaxed);
                    }
                }
                orbit_seeds.push(orbits);
            } else if s.is_self_dual() && verify_slice_fast(config.n, &s.comparators) {
                orbit_seeds.push(orbits);
            }
        }
    }
    if orbit_seeds.is_empty() {
        let mut fallback = config.clone();
        fallback.self_dual_only = false;
        return sorter_hunter_walk_with_control(seeds, &fallback, escape_slack, stop_flag, sink);
    }

    let seeds_owned = orbit_seeds;

    thread::scope(|scope| {
        for tid in 0..threads {
            let shared = Arc::clone(&shared);
            let cfg = config.clone();
            let seeds_ref = &seeds_owned;
            let ext_stop = stop_flag.clone();
            let sink_cb = sink.clone();
            scope.spawn(move || {
                let mut rng = Rng::from_seed(
                    cfg.seed ^ ((tid as u64 + 313).wrapping_mul(0x94d0_49bb_1331_11eb)),
                );
                let mut cache = BubbleCache::new(cfg.n, cfg.cache_blocks.max(4), &mut rng);
                let mut cur = seeds_ref[tid % seeds_ref.len()].clone();
                let mut cand_orbits: Vec<Comparator> = Vec::with_capacity(max_size_cap + 4);
                let mut expanded: Vec<Comparator> = Vec::with_capacity(max_size_cap + 4);
                let mut local_steps = 0u64;
                let mut stagnant = 0usize;

                while !shared.should_stop(&ext_stop) && Instant::now() < deadline {
                    if local_steps & 16383 == 0 {
                        shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
                        local_steps = 0;
                    }
                    local_steps += 1;

                    let prefix_len = cfg.keep_prefix_len.min(cur.len());
                    let span = cur.len().saturating_sub(prefix_len);
                    cand_orbits.clear();
                    cand_orbits.extend_from_slice(&cur);
                    let action = rng.gen_range(100);

                    if action < 18 && span > 1 && cand_orbits.len() > 1 {
                        let idx = prefix_len + rng.gen_range(span);
                        cand_orbits.remove(idx);
                    } else if action < 30 && span >= 1 {
                        let idx = prefix_len + rng.gen_range(span + 1);
                        let o = random_self_dual_orbit(cfg.n, &mut rng);
                        cand_orbits.insert(idx, o);
                    } else if action < 62 && span >= 1 {
                        let idx = prefix_len + rng.gen_range(span);
                        let old = cand_orbits[idx];
                        let mut other = rng.gen_range(cfg.n - 2);
                        if other >= old.i as usize {
                            other += 1;
                        }
                        if other >= old.j as usize {
                            other += 1;
                        }
                        let new_c = if (rng.next_u64() & 1) == 0 {
                            Comparator::new(old.i, other as u8)
                        } else {
                            Comparator::new(other as u8, old.j)
                        };
                        if !is_valid_self_dual_orbit(cfg.n, new_c) {
                            continue;
                        }
                        let d = new_c.reverse_wires(cfg.n);
                        cand_orbits[idx] = if new_c <= d { new_c } else { d };
                    } else if action < 82 && span >= 2 {
                        let k = prefix_len + rng.gen_range(span - 1);
                        cand_orbits.swap(k, k + 1);
                    } else if span >= 1 {
                        let idx = prefix_len + rng.gen_range(span);
                        cand_orbits[idx] = random_self_dual_orbit(cfg.n, &mut rng);
                    } else {
                        continue;
                    }

                    expand_self_dual_orbits_into(cfg.n, &cand_orbits, &mut expanded);
                    if expanded.len() > max_size_cap {
                        continue;
                    }
                    if !cache.passes_or_bubble(&expanded) {
                        stagnant += 1;
                        if stagnant > 40_000 {
                            stagnant = 0;
                            let guard = shared.pool_keys.lock().unwrap();
                            if !guard.1.is_empty() {
                                let pick = &guard.1[rng.gen_range(guard.1.len())];
                                cur = extract_self_dual_orbits(pick);
                            }
                        }
                        continue;
                    }

                    shared.cache_zero_hits.0.fetch_add(1, Ordering::Relaxed);
                    shared.full_verifies.0.fetch_add(1, Ordering::Relaxed);
                    let ver = if expanded.len() <= cfg.target_size {
                        verify_and_prune_l0(cfg.n, &expanded)
                    } else {
                        crate::verifier::verify_l0_reduced_or_ce(cfg.n, &expanded)
                            .map_or_else(|| Ok(expanded.clone()), Err)
                    };
                    match ver {
                        Ok(pruned_comps) => {
                            stagnant = 0;
                            let p_size = pruned_comps.len();
                            if p_size <= cfg.target_size {
                                let d = compute_depth_fast(cfg.n, &pruned_comps);
                                let depth_ok = cfg.max_depth.map_or(true, |md| d <= md);
                                if depth_ok {
                                    shared.valid_found.0.fetch_add(1, Ordering::Relaxed);
                                    let need_lock = !shared.pool_full.0.load(Ordering::Relaxed)
                                        || p_size <= shared.best_size_seen.0.load(Ordering::Relaxed);
                                    let pruned_net = Network::new(cfg.n, pruned_comps);
                                    if need_lock {
                                        let key = pruned_net.diversity_key();
                                        let mut emit_net = None;
                                        {
                                            let mut guard = shared.pool_keys.lock().unwrap();
                                            let (ref mut keys, ref mut pool, ref mut best) = *guard;
                                            let is_better = match best {
                                                None => true,
                                                Some(b) => {
                                                    p_size < b.size()
                                                        || (p_size == b.size() && d < b.depth())
                                                }
                                            };
                                            if is_better {
                                                debug_assert!(verify_slice_fast(cfg.n, &pruned_net.comparators));
                                                shared.best_size_seen.0.fetch_min(p_size, Ordering::Relaxed);
                                                *best = Some(pruned_net.clone());
                                            }
                                            if keys.insert(key) && pool.len() < cfg.diversity_pool_max {
                                                if sink_cb.is_some() {
                                                    emit_net = Some(pruned_net.clone());
                                                }
                                                pool.push(pruned_net.clone());
                                                if pool.len() >= cfg.diversity_pool_max {
                                                    shared.pool_full.0.store(true, Ordering::Relaxed);
                                                }
                                            }
                                            if cfg.stop_on_first_valid && p_size < cfg.target_size {
                                                shared.stop.0.store(true, Ordering::Relaxed);
                                            }
                                        }
                                        if let (Some(cb), Some(net)) = (&sink_cb, emit_net) {
                                            cb(net);
                                        }
                                    }
                                    if pruned_net.is_self_dual() {
                                        cur = extract_self_dual_orbits(&pruned_net);
                                    } else {
                                        std::mem::swap(&mut cur, &mut cand_orbits);
                                    }
                                } else {
                                    std::mem::swap(&mut cur, &mut cand_orbits);
                                }
                            } else {
                                std::mem::swap(&mut cur, &mut cand_orbits);
                            }
                        }
                        Err(ce) => {
                            cache.insert_front(ce);
                        }
                    }
                }
                shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
            });
        }
    });

    let elapsed_secs = start_time.elapsed().as_secs_f64();
    let guard = shared.pool_keys.lock().unwrap();
    let (_, ref pool, ref best) = *guard;
    let best_out = best.clone();
    let mut pool_out = pool.clone();
    pool_out.sort_by_key(|net| (net.size(), net.depth()));
    let (best_size, best_depth) = best_out
        .as_ref()
        .map_or((config.target_size, config.max_depth.unwrap_or(0)), |b| (b.size(), b.depth()));

    EvolverResult {
        best: best_out,
        pool: pool_out,
        stats: EvolverStats {
            total_steps: shared.total_steps.0.load(Ordering::Relaxed),
            restarts: shared.restarts.0.load(Ordering::Relaxed),
            cache_zero_hits: shared.cache_zero_hits.0.load(Ordering::Relaxed),
            full_verifies: shared.full_verifies.0.load(Ordering::Relaxed),
            valid_found: shared.valid_found.0.load(Ordering::Relaxed),
            distinct_valid: pool.len(),
            best_size,
            best_depth,
            best_error: 0,
            elapsed_secs,
        },
    }
}

/// Multi-threaded SorterHunter-style valid-network random walk.
pub fn sorter_hunter_walk(
    seeds: &[Network],
    config: &EvolverConfig,
    escape_slack: usize,
) -> EvolverResult {
    sorter_hunter_walk_with_control(seeds, config, escape_slack, None, None)
}

/// Multi-threaded SorterHunter-style valid-network random walk with optional external stop signal
/// and streaming [`NetworkSink`] for deduplicated fresh valid networks.
pub fn sorter_hunter_walk_with_control(
    seeds: &[Network],
    config: &EvolverConfig,
    escape_slack: usize,
    stop_flag: Option<Arc<AtomicBool>>,
    sink: Option<NetworkSink>,
) -> EvolverResult {
    assert!(!seeds.is_empty(), "sorter_hunter_walk requires at least one valid seed");
    assert!(config.n >= 2 && config.n <= MAX_SWAR_N);
    if config.self_dual_only {
        return sorter_hunter_self_dual_walk(seeds, config, escape_slack, stop_flag, sink);
    }

    let threads = config.threads.max(1);
    let deadline = Instant::now() + Duration::from_secs_f64(config.time_limit_secs.max(0.01));
    let start_time = Instant::now();

    let shared = Arc::new(SharedState::new(0, usize::MAX));

    {
        let mut guard = shared.pool_keys.lock().unwrap();
        let (ref mut keys, ref mut pool, ref mut best) = *guard;
        for s in seeds {
            if verify_slice_fast(config.n, &s.comparators) {
                let d = s.depth();
                let is_better = match best {
                    None => true,
                    Some(b) => s.size() < b.size() || (s.size() == b.size() && d < b.depth()),
                };
                if is_better {
                    shared.best_size_seen.0.fetch_min(s.size(), Ordering::Relaxed);
                    *best = Some(s.clone());
                }
                if keys.insert(s.diversity_key()) && pool.len() < config.diversity_pool_max {
                    pool.push(s.clone());
                    if pool.len() >= config.diversity_pool_max {
                        shared.pool_full.0.store(true, Ordering::Relaxed);
                    }
                }
            }
        }
    }

    let seeds_owned: Vec<Network> = seeds.to_vec();
    let max_size_cap = config.target_size + escape_slack;

    thread::scope(|scope| {
        for tid in 0..threads {
            let shared = Arc::clone(&shared);
            let cfg = config.clone();
            let seeds_ref = &seeds_owned;
            let ext_stop = stop_flag.clone();
            let sink_cb = sink.clone();
            scope.spawn(move || {
                let mut rng = Rng::from_seed(
                    cfg.seed ^ ((tid as u64 + 101).wrapping_mul(0x517c_c1b7_2722_0a95)),
                );
                let mut cache = BubbleCache::new(cfg.n, cfg.cache_blocks.max(4), &mut rng);
                let mut cur = seeds_ref[tid % seeds_ref.len()].comparators.clone();
                if (tid & 1) == 1 {
                    for c in &mut cur {
                        *c = c.reverse_wires(cfg.n);
                    }
                }
                let mut candidate: Vec<Comparator> = Vec::with_capacity(max_size_cap + 4);
                let mut local_steps = 0u64;
                let mut stagnant = 0usize;

                while !shared.should_stop(&ext_stop) && Instant::now() < deadline {
                    if local_steps & 16383 == 0 {
                        shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
                        local_steps = 0;
                    }
                    local_steps += 1;

                    let prefix_len = cfg.keep_prefix_len.min(cur.len());
                    let span = cur.len().saturating_sub(prefix_len);
                    candidate.clear();
                    candidate.extend_from_slice(&cur);
                    let action = rng.gen_range(100);

                    if action < 15 && span > 1 && candidate.len() > 1 {
                        let idx = prefix_len + rng.gen_range(span);
                        candidate.remove(idx);
                    } else if action < 28 && candidate.len() < max_size_cap {
                        let idx = prefix_len + rng.gen_range(span + 1);
                        let c = if rng.gen_range(2) == 0 && span > 0 {
                            candidate[prefix_len + rng.gen_range(span)]
                        } else {
                            rng.random_comparator(cfg.n)
                        };
                        candidate.insert(idx, c);
                    } else if action < 48 && span >= 2 {
                        let i1 = prefix_len + rng.gen_range(span);
                        let mut i2 = prefix_len + rng.gen_range(span - 1);
                        if i2 >= i1 {
                            i2 += 1;
                        }
                        let o1 = candidate[i1];
                        let o2 = candidate[i2];
                        if o1.i == o2.j || o2.i == o1.j {
                            continue;
                        }
                        candidate[i1] = Comparator::new(o1.i, o2.j);
                        candidate[i2] = Comparator::new(o2.i, o1.j);
                    } else if action < 70 && span >= 1 {
                        let idx = prefix_len + rng.gen_range(span);
                        let old = candidate[idx];
                        let mut other = rng.gen_range(cfg.n - 2);
                        if other >= old.i as usize {
                            other += 1;
                        }
                        if other >= old.j as usize {
                            other += 1;
                        }
                        candidate[idx] = if (rng.next_u64() & 1) == 0 {
                            Comparator::new(old.i, other as u8)
                        } else {
                            Comparator::new(other as u8, old.j)
                        };
                    } else if action < 85 && span >= 2 {
                        let start = prefix_len + rng.gen_range(span - 1);
                        let mut swapped = false;
                        for k in start..(candidate.len() - 1) {
                            if !candidate[k].disjoint(candidate[k + 1]) {
                                candidate.swap(k, k + 1);
                                swapped = true;
                                break;
                            }
                        }
                        if !swapped {
                            continue;
                        }
                    } else if span >= 1 {
                        let idx = prefix_len + rng.gen_range(span);
                        candidate[idx] = rng.random_comparator(cfg.n);
                    } else {
                        continue;
                    }

                    if !cache.passes_or_bubble(&candidate) {
                        stagnant += 1;
                        if stagnant > 50_000 {
                            stagnant = 0;
                            let guard = shared.pool_keys.lock().unwrap();
                            if !guard.1.is_empty() {
                                cur = guard.1[rng.gen_range(guard.1.len())].comparators.clone();
                            }
                        }
                        continue;
                    }

                    shared.cache_zero_hits.0.fetch_add(1, Ordering::Relaxed);
                    shared.full_verifies.0.fetch_add(1, Ordering::Relaxed);
                    match verify_and_prune_l0(cfg.n, &candidate) {
                        Ok(pruned_comps) => {
                            stagnant = 0;
                            let p_size = pruned_comps.len();
                            let d = compute_depth_fast(cfg.n, &pruned_comps);
                            let depth_ok = cfg.max_depth.map_or(true, |md| d <= md);

                            if depth_ok && p_size <= cfg.target_size {
                                shared.valid_found.0.fetch_add(1, Ordering::Relaxed);
                                let need_lock = !shared.pool_full.0.load(Ordering::Relaxed)
                                    || p_size <= shared.best_size_seen.0.load(Ordering::Relaxed);
                                if need_lock {
                                    let pruned_net = Network::new(cfg.n, pruned_comps);
                                    let key = pruned_net.diversity_key();
                                    let mut emit_net = None;
                                    {
                                        let mut guard = shared.pool_keys.lock().unwrap();
                                        let (ref mut keys, ref mut pool, ref mut best) = *guard;
                                        let is_better = match best {
                                            None => true,
                                            Some(b) => {
                                                p_size < b.size()
                                                    || (p_size == b.size() && d < b.depth())
                                            }
                                        };
                                        if is_better {
                                            debug_assert!(verify_slice_fast(cfg.n, &pruned_net.comparators));
                                            shared.best_size_seen.0.fetch_min(p_size, Ordering::Relaxed);
                                            *best = Some(pruned_net.clone());
                                        }
                                        if keys.insert(key) && pool.len() < cfg.diversity_pool_max {
                                            if sink_cb.is_some() {
                                                emit_net = Some(pruned_net.clone());
                                            }
                                            pool.push(pruned_net.clone());
                                            if pool.len() >= cfg.diversity_pool_max {
                                                shared.pool_full.0.store(true, Ordering::Relaxed);
                                            }
                                        }
                                        if cfg.stop_on_first_valid && p_size < cfg.target_size {
                                            shared.stop.0.store(true, Ordering::Relaxed);
                                        }
                                    }
                                    if let (Some(cb), Some(net)) = (&sink_cb, emit_net) {
                                        cb(net);
                                    }
                                    cur = pruned_net.comparators;
                                } else {
                                    cur = pruned_comps;
                                }
                            } else if candidate.len() <= max_size_cap {
                                std::mem::swap(&mut cur, &mut candidate);
                            }
                        }
                        Err(ce) => {
                            cache.insert_front(ce);
                        }
                    }
                }
                shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
            });
        }
    });

    let elapsed_secs = start_time.elapsed().as_secs_f64();
    let guard = shared.pool_keys.lock().unwrap();
    let (_, ref pool, ref best) = *guard;
    let best_out = best.clone();
    let mut pool_out = pool.clone();
    pool_out.sort_by_key(|net| (net.size(), net.depth()));
    let (best_size, best_depth) = best_out
        .as_ref()
        .map_or((config.target_size, config.max_depth.unwrap_or(0)), |b| (b.size(), b.depth()));

    EvolverResult {
        best: best_out,
        pool: pool_out,
        stats: EvolverStats {
            total_steps: shared.total_steps.0.load(Ordering::Relaxed),
            restarts: shared.restarts.0.load(Ordering::Relaxed),
            cache_zero_hits: shared.cache_zero_hits.0.load(Ordering::Relaxed),
            full_verifies: shared.full_verifies.0.load(Ordering::Relaxed),
            valid_found: shared.valid_found.0.load(Ordering::Relaxed),
            distinct_valid: pool.len(),
            best_size,
            best_depth,
            best_error: 0,
            elapsed_secs,
        },
    }
}

/// Early-layer ruin-and-recreate diversification helper.
pub fn early_layer_ruin_recreate(
    seed: &Network,
    early_layers: usize,
    max_slack: usize,
    config: &EvolverConfig,
) -> EvolverResult {
    early_layer_ruin_recreate_with_control(seed, early_layers, max_slack, config, None, None)
}

/// Early-layer ruin-and-recreate diversification helper with optional external stop signal
/// and streaming [`NetworkSink`] for deduplicated fresh valid networks.
pub fn early_layer_ruin_recreate_with_control(
    seed: &Network,
    early_layers: usize,
    max_slack: usize,
    config: &EvolverConfig,
    stop_flag: Option<Arc<AtomicBool>>,
    sink: Option<NetworkSink>,
) -> EvolverResult {
    assert!(seed.n >= 2 && seed.n <= MAX_SWAR_N);
    let layers = seed.layers();
    let el = early_layers.clamp(1, layers.len().max(1));
    let l0_end = layers.first().map_or(0, Vec::len);
    let early_end: usize = layers.iter().take(el).map(Vec::len).sum();
    let slack = max_slack.max(1);
    let base_cap = if config.target_size > 0 {
        config.target_size.min(seed.size())
    } else {
        seed.size()
    };
    let target_size = base_cap + slack;

    // Preserve strict self-duality via orbit-level ruin & repair when requested on even-N self-dual seeds.
    if config.self_dual_only && config.n.is_multiple_of(2) && seed.is_self_dual() {
        return early_layer_ruin_recreate_self_dual(
            seed,
            el,
            target_size,
            slack,
            config,
            stop_flag,
            sink,
        );
    }

    let threads = config.threads.max(1);
    let deadline = Instant::now() + Duration::from_secs_f64(config.time_limit_secs.max(0.05));
    let start_time = Instant::now();

    let shared = Arc::new(SharedState::new(u64::MAX, usize::MAX));

    let base_op = seed.output_set_fingerprint(early_end);
    let base_comps = seed.comparators.clone();
    let repair_init_temp = config.initial_temp.min(2.5).max(0.4);
    let repair_final_temp = config.final_temp.min(0.05).max(1e-3);

    thread::scope(|scope| {
        for tid in 0..threads {
            let shared = Arc::clone(&shared);
            let cfg = config.clone();
            let base_ref = &base_comps;
            let ext_stop = stop_flag.clone();
            let sink_cb = sink.clone();
            scope.spawn(move || {
                let mut rng = Rng::from_seed(
                    cfg.seed ^ ((tid as u64 + 709).wrapping_mul(0xbf58_476d_1ce4_e5b9)),
                );
                let mut cache = VectorCache::new(cfg.n, cfg.cache_blocks.max(8), &mut rng);
                let log_ratio = (repair_final_temp / repair_init_temp).max(1e-9).ln();
                let mut local_steps = 0u64;

                loop {
                    if shared.should_stop(&ext_stop) || Instant::now() >= deadline {
                        break;
                    }
                    let r_idx = shared.restarts.0.fetch_add(1, Ordering::Relaxed);
                    if r_idx >= cfg.max_restarts {
                        break;
                    }

                    let mut cur = base_ref.clone();
                    // Allow controlled Layer-0 escape moves (~35% of restarts or when el == 1)
                    // instead of permanently freezing Layer 0.
                    let allow_l0 = el == 1 || rng.gen_range(100) < 35;
                    let mut_lo = if !allow_l0 && l0_end < early_end {
                        l0_end
                    } else {
                        0
                    };
                    let span = early_end.saturating_sub(mut_lo);
                    if span > 0 {
                        let roll = rng.gen_range(100);
                        if roll < 50 && span >= 2 {
                            let i1 = mut_lo + rng.gen_range(span);
                            let mut i2 = mut_lo + rng.gen_range(span - 1);
                            if i2 >= i1 {
                                i2 += 1;
                            }
                            let o1 = cur[i1];
                            let o2 = cur[i2];
                            if o1.i != o2.j && o2.i != o1.j {
                                cur[i1] = Comparator::new(o1.i, o2.j);
                                cur[i2] = Comparator::new(o2.i, o1.j);
                            }
                        } else {
                            let idx = mut_lo + rng.gen_range(span);
                            let old = cur[idx];
                            let mut other = rng.gen_range(cfg.n - 2);
                            if other >= old.i as usize {
                                other += 1;
                            }
                            if other >= old.j as usize {
                                other += 1;
                            }
                            let new_c = if (rng.next_u64() & 1) == 0 {
                                Comparator::new(old.i, other as u8)
                            } else {
                                Comparator::new(other as u8, old.j)
                            };
                            cur[idx] = new_c;
                        }
                    }

                    let insert_count = if slack == 1 { 1 } else { 1 + rng.gen_range(slack) };
                    let tail_lo = early_end.min(cur.len());
                    for _ in 0..insert_count {
                        if cur.len() >= target_size {
                            break;
                        }
                        let pos = tail_lo + rng.gen_range(cur.len().saturating_sub(tail_lo) + 1);
                        let c = rng.random_comparator(cfg.n);
                        cur.insert(pos, c);
                    }

                    let warm = collect_failing_inputs_diverse(cfg.n, &cur, 128);
                    if !warm.is_empty() {
                        cache.inject_batch(&warm);
                    }

                    let steps = cfg.steps_per_restart.clamp(4_000, 60_000);
                    let (_, cur_err) = cache.eval(&cur, cfg.use_adjacent_inversions);
                    let mut cur_depth = compute_depth_fast(cfg.n, &cur);
                    let depth_penalty = |d: usize| -> f64 {
                        match cfg.max_depth {
                            Some(md) if d > md => (d - md) as f64 * 4.0,
                            _ => 0.0,
                        }
                    };
                    let mut cur_score = cur_err as f64 + depth_penalty(cur_depth);
                    let mut inv_temp = 1.0 / repair_init_temp.max(1e-9);

                    for step in 0..steps {
                        if step & 63 == 0 {
                            let frac = step as f64 / steps as f64;
                            let temp = repair_init_temp * (log_ratio * frac).exp();
                            inv_temp = 1.0 / temp.max(1e-9);
                        }
                        if step & 8191 == 0 {
                            if shared.should_stop(&ext_stop) || Instant::now() >= deadline {
                                break;
                            }
                            shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
                            local_steps = 0;
                        }
                        local_steps += 1;

                        let lock_prefix = if step < steps * 35 / 100 {
                            early_end.min(cur.len())
                        } else {
                            mut_lo.min(cur.len())
                        };
                        let Some(undo) = mutate(&mut cur, cfg.n, lock_prefix, cfg.dual_symmetric_prob, &mut rng) else {
                            continue;
                        };
                        let (new_unsorted, new_err) = cache.eval(&cur, cfg.use_adjacent_inversions);
                        let new_depth = if cfg.max_depth.is_some() {
                            compute_depth_fast(cfg.n, &cur)
                        } else {
                            cur_depth
                        };
                        let new_score = new_err as f64 + depth_penalty(new_depth);
                        let delta = new_score - cur_score;
                        let accept = delta <= 0.0 || {
                            let arg = -delta * inv_temp;
                            arg > -20.0 && rng.gen_f64() < arg.exp()
                        };
                        if accept {
                            cur_depth = new_depth;
                            cur_score = new_score;
                            if new_unsorted == 0 {
                                shared.cache_zero_hits.0.fetch_add(1, Ordering::Relaxed);
                                shared.full_verifies.0.fetch_add(1, Ordering::Relaxed);
                                let ver = if cfg.prune_valid {
                                    verify_and_prune_l0(cfg.n, &cur)
                                } else {
                                    crate::verifier::verify_l0_reduced_or_ce(cfg.n, &cur)
                                        .map_or_else(|| Ok(cur.clone()), Err)
                                };
                                match ver {
                                    Ok(pruned_comps) => {
                                        let net = Network::new(cfg.n, pruned_comps);
                                        let d = net.depth();
                                        let depth_ok = cfg.max_depth.map_or(true, |md| d <= md);
                                        if depth_ok && net.size() <= target_size {
                                            let op_fp = net.output_set_fingerprint(early_end.min(net.size()));
                                            let key = op_fp ^ net.diversity_key().rotate_left(17);
                                            if op_fp != base_op || net.size() < seed.size() {
                                                shared.valid_found.0.fetch_add(1, Ordering::Relaxed);
                                                let mut emit_net = None;
                                                {
                                                    let mut guard = shared.pool_keys.lock().unwrap();
                                                    let (ref mut keys, ref mut pool, ref mut best) = *guard;
                                                    let is_better = match best {
                                                        None => true,
                                                        Some(b) => {
                                                            net.size() < b.size()
                                                                || (net.size() == b.size() && d < b.depth())
                                                        }
                                                    };
                                                    if is_better {
                                                        debug_assert!(verify_slice_fast(cfg.n, &net.comparators));
                                                        shared.best_size_seen.0.fetch_min(net.size(), Ordering::Relaxed);
                                                        *best = Some(net.clone());
                                                        shared.best_error.0.store(0, Ordering::Relaxed);
                                                    }
                                                    if keys.insert(key) && pool.len() < cfg.diversity_pool_max {
                                                        if sink_cb.is_some() {
                                                            emit_net = Some(net.clone());
                                                        }
                                                        pool.push(net);
                                                        if pool.len() >= cfg.diversity_pool_max {
                                                            shared.pool_full.0.store(true, Ordering::Relaxed);
                                                        }
                                                    }
                                                }
                                                if let (Some(cb), Some(n_emit)) = (&sink_cb, emit_net) {
                                                    cb(n_emit);
                                                }
                                                break;
                                            }
                                        }
                                    }
                                    Err(ce0) => {
                                        let mut ce = collect_failing_inputs_diverse(cfg.n, &cur, 32);
                                        if ce.is_empty() {
                                            ce.push(ce0);
                                        }
                                        cache.inject_batch(&ce);
                                        let (_, e) = cache.eval(&cur, cfg.use_adjacent_inversions);
                                        cur_score = e as f64 + depth_penalty(cur_depth);
                                    }
                                }
                            }
                        } else {
                            undo.revert(&mut cur);
                        }
                    }
                }
                shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
            });
        }
    });

    let elapsed_secs = start_time.elapsed().as_secs_f64();
    let guard = shared.pool_keys.lock().unwrap();
    let (_, ref pool, ref best) = *guard;
    let best_out = best.clone();
    let mut pool_out = pool.clone();
    pool_out.sort_by_key(|net| (net.size(), net.depth()));
    let (best_size, best_depth, best_error) = if let Some(ref b) = best_out {
        (b.size(), b.depth(), 0)
    } else {
        (target_size, config.max_depth.unwrap_or(0), shared.best_error.0.load(Ordering::Relaxed))
    };

    EvolverResult {
        best: best_out,
        pool: pool_out,
        stats: EvolverStats {
            total_steps: shared.total_steps.0.load(Ordering::Relaxed),
            restarts: shared.restarts.0.load(Ordering::Relaxed),
            cache_zero_hits: shared.cache_zero_hits.0.load(Ordering::Relaxed),
            full_verifies: shared.full_verifies.0.load(Ordering::Relaxed),
            valid_found: shared.valid_found.0.load(Ordering::Relaxed),
            distinct_valid: pool.len(),
            best_size,
            best_depth,
            best_error,
            elapsed_secs,
        },
    }
}

/// Strictly self-dual orbit-level early-layer ruin-and-recreate (even `N`, self-dual seed).
fn early_layer_ruin_recreate_self_dual(
    seed: &Network,
    el: usize,
    target_size: usize,
    slack: usize,
    config: &EvolverConfig,
    stop_flag: Option<Arc<AtomicBool>>,
    sink: Option<NetworkSink>,
) -> EvolverResult {
    let n = seed.n;
    let layers = seed.layers();
    let mut layer_orbit_counts = Vec::with_capacity(layers.len());
    for layer in &layers {
        let mut seen = HashSet::new();
        for &c in layer {
            let d = c.reverse_wires(n);
            seen.insert(if c <= d { c } else { d });
        }
        layer_orbit_counts.push(seen.len());
    }
    let l0_orbits = layer_orbit_counts.first().copied().unwrap_or(0);
    let early_orbits: usize = layer_orbit_counts.iter().take(el).sum();
    let early_end_comps: usize = layers.iter().take(el).map(Vec::len).sum();
    let base_orbits = extract_self_dual_orbits(seed);
    let base_op = seed.output_set_fingerprint(early_end_comps.min(seed.size()));

    let threads = config.threads.max(1);
    let deadline = Instant::now() + Duration::from_secs_f64(config.time_limit_secs.max(0.05));
    let start_time = Instant::now();
    let shared = Arc::new(SharedState::new(u64::MAX, usize::MAX));
    let repair_init_temp = config.initial_temp.min(2.5).max(0.4);
    let repair_final_temp = config.final_temp.min(0.05).max(1e-3);

    thread::scope(|scope| {
        for tid in 0..threads {
            let shared = Arc::clone(&shared);
            let cfg = config.clone();
            let base_ref = &base_orbits;
            let ext_stop = stop_flag.clone();
            let sink_cb = sink.clone();
            scope.spawn(move || {
                let mut rng = Rng::from_seed(
                    cfg.seed ^ ((tid as u64 + 911).wrapping_mul(0xbf58_476d_1ce4_e5b9)),
                );
                let mut cache = VectorCache::new(cfg.n, cfg.cache_blocks.max(8), &mut rng);
                let log_ratio = (repair_final_temp / repair_init_temp).max(1e-9).ln();
                let mut expanded = Vec::with_capacity(target_size + 4);
                let mut cand_orbits = Vec::with_capacity(base_ref.len() + slack + 4);
                let mut local_steps = 0u64;

                let orbit_expanded_len = |orbits: &[Comparator]| -> usize {
                    orbits
                        .iter()
                        .map(|&c| if c.reverse_wires(cfg.n) == c { 1 } else { 2 })
                        .sum()
                };

                loop {
                    if shared.should_stop(&ext_stop) || Instant::now() >= deadline {
                        break;
                    }
                    let r_idx = shared.restarts.0.fetch_add(1, Ordering::Relaxed);
                    if r_idx >= cfg.max_restarts {
                        break;
                    }

                    let mut cur = base_ref.clone();
                    let allow_l0 = el == 1 || rng.gen_range(100) < 35;
                    let mut_lo = if !allow_l0 && l0_orbits < early_orbits {
                        l0_orbits
                    } else {
                        0
                    };
                    let span = early_orbits
                        .saturating_sub(mut_lo)
                        .min(cur.len().saturating_sub(mut_lo));
                    if span > 0 {
                        let idx = mut_lo + rng.gen_range(span);
                        let old = cur[idx];
                        let mut replaced = false;
                        for _ in 0..6 {
                            let mut other = rng.gen_range(cfg.n - 2);
                            if other >= old.i as usize {
                                other += 1;
                            }
                            if other >= old.j as usize {
                                other += 1;
                            }
                            let c = if (rng.next_u64() & 1) == 0 {
                                Comparator::new(old.i, other as u8)
                            } else {
                                Comparator::new(other as u8, old.j)
                            };
                            if is_valid_self_dual_orbit(cfg.n, c) {
                                let d = c.reverse_wires(cfg.n);
                                let rep = if c <= d { c } else { d };
                                let delta = (if d == c { 1isize } else { 2 })
                                    - (if old.reverse_wires(cfg.n) == old {
                                        1isize
                                    } else {
                                        2
                                    });
                                if (orbit_expanded_len(&cur) as isize + delta) as usize
                                    <= target_size
                                {
                                    cur[idx] = rep;
                                    replaced = true;
                                    break;
                                }
                            }
                        }
                        if !replaced && span >= 2 {
                            let idx2 = mut_lo + rng.gen_range(span);
                            cur.swap(idx, idx2);
                        }
                    }

                    let insert_orbits = (slack / 2).max(1);
                    let tail_lo = early_orbits.min(cur.len());
                    for _ in 0..insert_orbits {
                        let cur_sz = orbit_expanded_len(&cur);
                        if cur_sz >= target_size {
                            break;
                        }
                        let c = random_self_dual_orbit(cfg.n, &mut rng);
                        let add = if c.reverse_wires(cfg.n) == c { 1 } else { 2 };
                        if cur_sz + add <= target_size {
                            let pos =
                                tail_lo + rng.gen_range(cur.len().saturating_sub(tail_lo) + 1);
                            cur.insert(pos, c);
                        }
                    }

                    expand_self_dual_orbits_into(cfg.n, &cur, &mut expanded);
                    let warm = collect_failing_inputs_diverse(cfg.n, &expanded, 128);
                    if !warm.is_empty() {
                        cache.inject_batch(&warm);
                    }

                    let steps = cfg.steps_per_restart.clamp(4_000, 60_000);
                    let (_, cur_err) = cache.eval(&expanded, cfg.use_adjacent_inversions);
                    let mut cur_depth = compute_depth_fast(cfg.n, &expanded);
                    let depth_penalty = |d: usize| -> f64 {
                        match cfg.max_depth {
                            Some(md) if d > md => (d - md) as f64 * 4.0,
                            _ => 0.0,
                        }
                    };
                    let mut cur_score = cur_err as f64 + depth_penalty(cur_depth);
                    let mut inv_temp = 1.0 / repair_init_temp.max(1e-9);

                    for step in 0..steps {
                        if step & 63 == 0 {
                            let frac = step as f64 / steps as f64;
                            let temp = repair_init_temp * (log_ratio * frac).exp();
                            inv_temp = 1.0 / temp.max(1e-9);
                        }
                        if step & 8191 == 0 {
                            if shared.should_stop(&ext_stop) || Instant::now() >= deadline {
                                break;
                            }
                            shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
                            local_steps = 0;
                        }
                        local_steps += 1;

                        let lock_prefix = if step < steps * 35 / 100 {
                            early_orbits.min(cur.len())
                        } else {
                            mut_lo.min(cur.len())
                        };
                        let mspan = cur.len().saturating_sub(lock_prefix);
                        if mspan == 0 {
                            break;
                        }
                        cand_orbits.clear();
                        cand_orbits.extend_from_slice(&cur);
                        let roll = rng.gen_range(100);
                        if roll < 55 {
                            let idx = lock_prefix + rng.gen_range(mspan);
                            let old = cand_orbits[idx];
                            let mut other = rng.gen_range(cfg.n - 2);
                            if other >= old.i as usize {
                                other += 1;
                            }
                            if other >= old.j as usize {
                                other += 1;
                            }
                            let c = if (rng.next_u64() & 1) == 0 {
                                Comparator::new(old.i, other as u8)
                            } else {
                                Comparator::new(other as u8, old.j)
                            };
                            if !is_valid_self_dual_orbit(cfg.n, c) {
                                continue;
                            }
                            let d = c.reverse_wires(cfg.n);
                            cand_orbits[idx] = if c <= d { c } else { d };
                        } else if roll < 80 && mspan >= 2 {
                            let i1 = lock_prefix + rng.gen_range(mspan);
                            let i2 = lock_prefix + rng.gen_range(mspan);
                            cand_orbits.swap(i1, i2);
                        } else {
                            let idx = lock_prefix + rng.gen_range(mspan);
                            cand_orbits[idx] = random_self_dual_orbit(cfg.n, &mut rng);
                        }
                        if orbit_expanded_len(&cand_orbits) > target_size {
                            continue;
                        }

                        expand_self_dual_orbits_into(cfg.n, &cand_orbits, &mut expanded);
                        let (new_unsorted, new_err) =
                            cache.eval(&expanded, cfg.use_adjacent_inversions);
                        let new_depth = if cfg.max_depth.is_some() {
                            compute_depth_fast(cfg.n, &expanded)
                        } else {
                            cur_depth
                        };
                        let new_score = new_err as f64 + depth_penalty(new_depth);
                        let delta = new_score - cur_score;
                        let accept = delta <= 0.0 || {
                            let arg = -delta * inv_temp;
                            arg > -20.0 && rng.gen_f64() < arg.exp()
                        };
                        if accept {
                            std::mem::swap(&mut cur, &mut cand_orbits);
                            cur_depth = new_depth;
                            cur_score = new_score;
                            if new_unsorted == 0 {
                                shared.cache_zero_hits.0.fetch_add(1, Ordering::Relaxed);
                                shared.full_verifies.0.fetch_add(1, Ordering::Relaxed);
                                let ver = if cfg.prune_valid {
                                    verify_and_prune_l0(cfg.n, &expanded)
                                } else {
                                    crate::verifier::verify_l0_reduced_or_ce(cfg.n, &expanded)
                                        .map_or_else(|| Ok(expanded.clone()), Err)
                                };
                                match ver {
                                    Ok(pruned_comps) => {
                                        let pruned_net = Network::new(cfg.n, pruned_comps);
                                        let net = if pruned_net.is_self_dual() {
                                            pruned_net
                                        } else {
                                            Network::new(cfg.n, expanded.clone())
                                        };
                                        let d = net.depth();
                                        let depth_ok = cfg.max_depth.map_or(true, |md| d <= md);
                                        if depth_ok
                                            && net.size() <= target_size
                                            && net.is_self_dual()
                                        {
                                            let op_fp = net.output_set_fingerprint(
                                                early_end_comps.min(net.size()),
                                            );
                                            let key = op_fp ^ net.diversity_key().rotate_left(17);
                                            if op_fp != base_op || net.size() < seed.size() {
                                                shared
                                                    .valid_found
                                                    .0
                                                    .fetch_add(1, Ordering::Relaxed);
                                                let mut emit_net = None;
                                                {
                                                    let mut guard =
                                                        shared.pool_keys.lock().unwrap();
                                                    let (ref mut keys, ref mut pool, ref mut best) =
                                                        *guard;
                                                    let is_better = match best {
                                                        None => true,
                                                        Some(b) => {
                                                            net.size() < b.size()
                                                                || (net.size() == b.size()
                                                                    && d < b.depth())
                                                        }
                                                    };
                                                    if is_better {
                                                        debug_assert!(verify_slice_fast(
                                                            cfg.n,
                                                            &net.comparators
                                                        ));
                                                        shared
                                                            .best_size_seen
                                                            .0
                                                            .fetch_min(net.size(), Ordering::Relaxed);
                                                        *best = Some(net.clone());
                                                        shared
                                                            .best_error
                                                            .0
                                                            .store(0, Ordering::Relaxed);
                                                    }
                                                    if keys.insert(key)
                                                        && pool.len() < cfg.diversity_pool_max
                                                    {
                                                        if sink_cb.is_some() {
                                                            emit_net = Some(net.clone());
                                                        }
                                                        pool.push(net);
                                                        if pool.len() >= cfg.diversity_pool_max {
                                                            shared
                                                                .pool_full
                                                                .0
                                                                .store(true, Ordering::Relaxed);
                                                        }
                                                    }
                                                }
                                                if let (Some(cb), Some(n_emit)) =
                                                    (&sink_cb, emit_net)
                                                {
                                                    cb(n_emit);
                                                }
                                                break;
                                            }
                                        }
                                    }
                                    Err(ce0) => {
                                        let mut ce =
                                            collect_failing_inputs_diverse(cfg.n, &expanded, 32);
                                        if ce.is_empty() {
                                            ce.push(ce0);
                                        }
                                        cache.inject_batch(&ce);
                                        let (_, e) =
                                            cache.eval(&expanded, cfg.use_adjacent_inversions);
                                        cur_score = e as f64 + depth_penalty(cur_depth);
                                    }
                                }
                            }
                        }
                    }
                }
                shared.total_steps.0.fetch_add(local_steps, Ordering::Relaxed);
            });
        }
    });

    let elapsed_secs = start_time.elapsed().as_secs_f64();
    let guard = shared.pool_keys.lock().unwrap();
    let (_, ref pool, ref best) = *guard;
    let best_out = best.clone();
    let mut pool_out = pool.clone();
    pool_out.sort_by_key(|net| (net.size(), net.depth()));
    let (best_size, best_depth, best_error) = if let Some(ref b) = best_out {
        (b.size(), b.depth(), 0)
    } else {
        (
            target_size,
            config.max_depth.unwrap_or(0),
            shared.best_error.0.load(Ordering::Relaxed),
        )
    };

    EvolverResult {
        best: best_out,
        pool: pool_out,
        stats: EvolverStats {
            total_steps: shared.total_steps.0.load(Ordering::Relaxed),
            restarts: shared.restarts.0.load(Ordering::Relaxed),
            cache_zero_hits: shared.cache_zero_hits.0.load(Ordering::Relaxed),
            full_verifies: shared.full_verifies.0.load(Ordering::Relaxed),
            valid_found: shared.valid_found.0.load(Ordering::Relaxed),
            distinct_valid: pool.len(),
            best_size,
            best_depth,
            best_error,
            elapsed_secs,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verifier::verify_exhaustive_swar;

    #[test]
    fn test_evolver_solves_n4_and_n5() {
        let cfg4 = EvolverConfig {
            n: 4,
            target_size: 5,
            max_depth: Some(3),
            threads: 2,
            steps_per_restart: 2_000,
            max_restarts: 50,
            time_limit_secs: 2.0,
            seed: 123,
            initial_temp: 2.0,
            final_temp: 0.05,
            cache_blocks: 1,
            diversity_pool_max: 8,
            keep_prefix_len: 0,
            use_adjacent_inversions: true,
            dual_symmetric_prob: 0.1,
            prune_valid: true,
            stop_on_first_valid: true,
            perturb_strength: 3,
            self_dual_only: false,
        };
        let res4 = run_evolver(&cfg4, &[]);
        let best = res4.best.expect("evolver should easily solve N=4 size=5 depth=3");
        assert!(best.size() <= 5);
        assert!(best.depth() <= 3);
        assert!(verify_exhaustive_swar(&best).valid);

        let cfg5 = EvolverConfig {
            n: 5,
            target_size: 9,
            max_depth: Some(5),
            threads: 2,
            steps_per_restart: 5_000,
            max_restarts: 80,
            time_limit_secs: 3.0,
            seed: 7,
            initial_temp: 3.0,
            final_temp: 0.05,
            cache_blocks: 1,
            diversity_pool_max: 8,
            stop_on_first_valid: true,
            ..Default::default()
        };
        let res5 = run_evolver(&cfg5, &[]);
        let best5 = res5.best.expect("evolver should solve N=5 size=9 depth=5");
        assert!(best5.size() <= 9);
        assert!(best5.depth() <= 5);
        assert!(verify_exhaustive_swar(&best5).valid);
    }

    #[test]
    fn test_diversify_pool_from_seed() {
        let seed = crate::baselines::builtin_network(6).unwrap();
        let cfg = EvolverConfig {
            n: 6,
            target_size: 12,
            max_depth: None,
            threads: 2,
            steps_per_restart: 4_000,
            max_restarts: 40,
            time_limit_secs: 2.0,
            seed: 99,
            initial_temp: 2.5,
            final_temp: 0.05,
            cache_blocks: 2,
            diversity_pool_max: 6,
            perturb_strength: 3,
            ..Default::default()
        };
        let res = diversify_pool(&[seed], &cfg);
        assert!(res.pool.len() >= 2, "expected multiple distinct N=6 networks, got {}", res.pool.len());
        for net in &res.pool {
            assert!(verify_exhaustive_swar(net).valid);
            assert!(net.size() <= 12);
        }
    }

    #[test]
    fn test_sorter_hunter_walk_diversifies_and_trims() {
        // Start from optimal N=6 (12 CEs) with a redundant comparator appended (13 CEs).
        let mut seed = crate::baselines::builtin_network(6).unwrap();
        seed.comparators.push(Comparator::new(0, 1));
        let cfg = EvolverConfig {
            n: 6,
            target_size: 13,
            max_depth: None,
            threads: 2,
            time_limit_secs: 0.5,
            seed: 314,
            cache_blocks: 2,
            diversity_pool_max: 10,
            ..Default::default()
        };
        let res = sorter_hunter_walk(&[seed], &cfg, 1);
        let best = res.best.expect("should keep/improve valid network");
        assert!(best.size() <= 12, "expected trim to <= 12, got {}", best.size());
        assert!(verify_exhaustive_swar(&best).valid);
        assert!(res.pool.len() >= 2, "expected diverse pool, got {}", res.pool.len());
    }

    #[test]
    fn test_self_dual_walk_and_early_ruin_recreate() {
        let seed8 = crate::baselines::builtin_network(8).unwrap();
        assert!(seed8.is_self_dual());
        let sd_cfg = EvolverConfig {
            n: 8,
            target_size: 19,
            max_depth: None,
            threads: 2,
            time_limit_secs: 0.4,
            seed: 2026,
            cache_blocks: 2,
            diversity_pool_max: 8,
            self_dual_only: true,
            ..Default::default()
        };
        let sd_res = sorter_hunter_walk(&[seed8.clone()], &sd_cfg, 2);
        assert!(!sd_res.pool.is_empty());
        for net in &sd_res.pool {
            assert!(verify_exhaustive_swar(net).valid);
            assert!(net.is_self_dual(), "self-dual walk produced non-self-dual network");
        }

        let seed6 = crate::baselines::builtin_network(6).unwrap();
        let rr_cfg = EvolverConfig {
            n: 6,
            target_size: 14,
            max_depth: None,
            threads: 2,
            steps_per_restart: 3_000,
            max_restarts: 50,
            time_limit_secs: 1.5,
            seed: 777,
            initial_temp: 2.5,
            final_temp: 0.05,
            cache_blocks: 2,
            diversity_pool_max: 6,
            ..Default::default()
        };
        let rr_res = early_layer_ruin_recreate(&seed6, 2, 2, &rr_cfg);
        for net in &rr_res.pool {
            assert!(verify_exhaustive_swar(net).valid);
            assert!(net.size() <= seed6.size() + 2);
        }
    }
}
