//! Independent ground-truth verifiers for sorting networks.
//!
//! Provides both:
//! 1. High-throughput `u64` SWAR bit-sliced exhaustive verifiers testing ALL `2^n`
//!    0-1 vectors (zero pruned vectors), plus fast counterexample harvesting for CEGAR.
//! 2. A minimal, dead-simple scalar reference verifier [`verify_exhaustive_scalar`]
//!    with zero bit-tricks or optimization assumptions.

use crate::network::{
    Comparator, MAX_SWAR_N, Network, SWAR_BASIS, compute_depth,
};
use std::sync::OnceLock;
use std::thread;

/// Default maximum number of counterexamples recorded by [`verify_exhaustive_swar`].
pub const DEFAULT_MAX_COUNTEREXAMPLES: usize = 64;

/// Result of an exhaustive `2^n` verification pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerificationResult {
    pub n: usize,
    pub size: usize,
    pub depth: usize,
    pub total_inputs: u64,
    pub unsorted_count: u64,
    pub valid: bool,
    pub first_counterexample: Option<u32>,
    pub counterexamples: Vec<u32>,
}

/// Evaluates `bad` bitmask for 64 parallel vectors stored in `wires[0..n]`.
///
/// Lane `b` is set in the returned mask iff there exists `k` with
/// `wires[k][b] == 1` and `wires[k + 1][b] == 0`.
#[inline]
fn unsorted_lane_mask(wires: &[u64; MAX_SWAR_N], n: usize) -> u64 {
    let mut bad = 0u64;
    for k in 0..n.saturating_sub(1) {
        bad |= wires[k] & !wires[k + 1];
    }
    bad
}

#[inline]
fn init_chunk_wires(wires: &mut [u64; MAX_SWAR_N], n: usize, chunk: u64) {
    let basis_n = n.min(6);
    for w in 0..basis_n {
        wires[w] = SWAR_BASIS[w];
    }
    for w in 6..n {
        wires[w] = 0u64.wrapping_sub((chunk >> (w - 6)) & 1);
    }
}

/// Exhaustively verifies ALL `2^n` 0-1 input vectors using `u64` SWAR bit-slicing.
///
/// Zero input vectors are pruned or skipped. Returns the exact count of unsorted
/// outputs and up to `DEFAULT_MAX_COUNTEREXAMPLES` failing input vectors.
pub fn verify_exhaustive_swar(net: &Network) -> VerificationResult {
    verify_exhaustive_swar_comparators(net.n, &net.comparators)
}

/// Exhaustively verifies ALL `2^n` 0-1 input vectors for a raw comparator slice.
pub fn verify_exhaustive_swar_comparators(n: usize, comparators: &[Comparator]) -> VerificationResult {
    assert!(n <= MAX_SWAR_N, "SWAR verifier supports n <= {MAX_SWAR_N}, got {n}");
    for &c in comparators {
        assert!(c.is_valid(n), "invalid comparator {c} for n={n}");
    }
    let total_inputs = 1u64 << n;
    let depth = compute_depth(n, comparators);
    if n <= 1 {
        return VerificationResult {
            n,
            size: comparators.len(),
            depth,
            total_inputs,
            unsorted_count: 0,
            valid: true,
            first_counterexample: None,
            counterexamples: Vec::new(),
        };
    }

    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];
    let mut unsorted_count = 0u64;
    let mut counterexamples = Vec::new();

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        for &comp in comparators {
            comp.apply_swar(&mut wires);
        }
        let mut bad = unsorted_lane_mask(&wires, n) & valid_mask;
        if bad != 0 {
            unsorted_count += bad.count_ones() as u64;
            while bad != 0 && counterexamples.len() < DEFAULT_MAX_COUNTEREXAMPLES {
                let lane = bad.trailing_zeros();
                bad &= bad - 1;
                counterexamples.push(((chunk << 6) | lane as u64) as u32);
            }
        }
    }

    VerificationResult {
        n,
        size: comparators.len(),
        depth,
        total_inputs,
        unsorted_count,
        valid: unsorted_count == 0,
        first_counterexample: counterexamples.first().copied(),
        counterexamples,
    }
}

/// Multi-threaded exhaustive SWAR verifier for larger `n` (e.g., `n >= 18`).
///
/// Still checks ALL `2^n` inputs with zero pruning.
pub fn verify_exhaustive_swar_parallel(net: &Network, threads: usize) -> VerificationResult {
    let n = net.n;
    if n < 14 || threads <= 1 {
        return verify_exhaustive_swar(net);
    }
    assert!(n <= MAX_SWAR_N, "SWAR verifier supports n <= {MAX_SWAR_N}, got {n}");
    for &c in &net.comparators {
        assert!(c.is_valid(n), "invalid comparator {c} for n={n}");
    }

    let chunks = 1u64 << (n - 6);
    let t = threads.min(chunks as usize).max(1);
    let per = chunks.div_ceil(t as u64);
    let comps = net.comparators.as_slice();

    let (unsorted_count, mut counterexamples) = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(t);
        for ti in 0..t {
            let start = ti as u64 * per;
            let end = (start + per).min(chunks);
            if start >= end {
                continue;
            }
            handles.push(scope.spawn(move || {
                let mut wires = [0u64; MAX_SWAR_N];
                let mut local_unsorted = 0u64;
                let mut local_ce = Vec::new();
                for chunk in start..end {
                    init_chunk_wires(&mut wires, n, chunk);
                    for &comp in comps {
                        comp.apply_swar(&mut wires);
                    }
                    let mut bad = unsorted_lane_mask(&wires, n);
                    if bad != 0 {
                        local_unsorted += bad.count_ones() as u64;
                        while bad != 0 && local_ce.len() < DEFAULT_MAX_COUNTEREXAMPLES {
                            let lane = bad.trailing_zeros();
                            bad &= bad - 1;
                            local_ce.push(((chunk << 6) | lane as u64) as u32);
                        }
                    }
                }
                (local_unsorted, local_ce)
            }));
        }

        let mut total_unsorted = 0u64;
        let mut ce = Vec::new();
        for h in handles {
            let (u, local_ce) = h.join().expect("verifier worker panicked");
            total_unsorted += u;
            for x in local_ce {
                if ce.len() < DEFAULT_MAX_COUNTEREXAMPLES {
                    ce.push(x);
                }
            }
        }
        (total_unsorted, ce)
    });

    counterexamples.sort_unstable();
    VerificationResult {
        n,
        size: net.comparators.len(),
        depth: compute_depth(n, &net.comparators),
        total_inputs: 1u64 << n,
        unsorted_count,
        valid: unsorted_count == 0,
        first_counterexample: counterexamples.first().copied(),
        counterexamples,
    }
}

#[inline]
fn apply_swar_fixed(comp: Comparator, wires: &mut [u64; MAX_SWAR_N]) {
    let i = comp.i as usize;
    let j = comp.j as usize;
    let a = wires[i];
    let b = wires[j];
    wires[i] = a & b;
    wires[j] = a | b;
}

/// Precomputed exact base-3 chunks for 5 disjoint leading comparators (`3^5 = 243` states).
///
/// For any disjoint pair `(a, b)`, `min/max` maps `{00, 01, 10, 11} -> {00, 01, 11}` (exact 3 states).
/// Packing 5 pairs into 4 64-lane SWAR chunks yields 243/256 (94.9%) lane utilization with zero
/// per-call initialization overhead.
pub(crate) struct Base3Table5 {
    pub chunks: [[[u64; 2]; 5]; 4],
    pub masks: [u64; 4],
}

pub(crate) fn base3_table_5() -> &'static Base3Table5 {
    static TABLE: OnceLock<Base3Table5> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut chunks = [[[0u64; 2]; 5]; 4];
        for idx in 0..243usize {
            let chunk = idx >> 6;
            let bit = 1u64 << (idx & 63);
            let mut rem = idx;
            for p in 0..5 {
                let d = rem % 3;
                rem /= 3;
                if d == 1 {
                    chunks[chunk][p][1] |= bit;
                } else if d == 2 {
                    chunks[chunk][p][0] |= bit;
                    chunks[chunk][p][1] |= bit;
                }
            }
        }
        let masks = [!0u64, !0u64, !0u64, (1u64 << (243 - 192)) - 1];
        Base3Table5 { chunks, masks }
    })
}

/// Finds the maximal leading prefix of mutually disjoint comparators in `comps`.
///
/// Returns `(l0_len, pairs, unpaired_wires)` where `pairs` has length `l0_len`.
#[inline]
pub(crate) fn extract_disjoint_l0(n: usize, comps: &[Comparator]) -> (usize, [Comparator; 16], usize, [u8; MAX_SWAR_N], usize) {
    let mut used = 0u32;
    let mut pairs = [Comparator { i: 0, j: 0 }; 16];
    let mut p_len = 0usize;
    let mut l0_len = 0usize;
    for &c in comps {
        let bit_i = 1u32 << c.i;
        let bit_j = 1u32 << c.j;
        if (used & (bit_i | bit_j)) != 0 || p_len >= 16 {
            break;
        }
        used |= bit_i | bit_j;
        pairs[p_len] = c;
        p_len += 1;
        l0_len += 1;
    }
    let mut singles = [0u8; MAX_SWAR_N];
    let mut s_len = 0usize;
    for w in 0..n {
        if (used & (1u32 << w)) == 0 {
            singles[s_len] = w as u8;
            s_len += 1;
        }
    }
    (l0_len, pairs, p_len, singles, s_len)
}

/// Reconstructs the exact entry input vector for a failing lane of a `Base3Table5` chunk.
#[inline]
fn reconstruct_l0_ce(
    hi_bits: u32,
    low_pairs: &[Comparator],
    tbl: &Base3Table5,
    lc: usize,
    lane: u32,
) -> u32 {
    let mut v = hi_bits;
    for (p, &c) in low_pairs.iter().enumerate() {
        let bi = ((tbl.chunks[lc][p][0] >> lane) & 1) as u32;
        let bj = ((tbl.chunks[lc][p][1] >> lane) & 1) as u32;
        v |= (bi << c.i) | (bj << c.j);
    }
    v
}

/// Exact single-pass SWAR validity check using leading-disjoint-`L0` image reduction.
///
/// Mathematically 100% equivalent to checking all `2^n` inputs: every comparator `(i, j)` in the
/// maximal disjoint leading prefix `L0` maps `{0,1}^2 -> {(0,0),(0,1),(1,1)}`, so evaluating the
/// tail on the exact image `O(L0)` covers every reachable state (`3^P * 2^(n-2P)` vs `2^n`).
/// Returns `None` iff valid, or `Some(failing_input)` where `full(failing_input)` is unsorted.
pub fn verify_l0_reduced_or_ce(n: usize, comparators: &[Comparator]) -> Option<u32> {
    if n <= 1 {
        return None;
    }
    debug_assert!(n <= MAX_SWAR_N);
    let (l0_len, pairs, p_len, singles, s_len) = extract_disjoint_l0(n, comparators);
    if p_len < 5 {
        return verify_slice_fast_or_ce(n, comparators);
    }

    let tbl = base3_table_5();
    let tail = &comparators[l0_len..];
    let hi_pairs = &pairs[5..p_len];
    let low_pairs = &pairs[..5];
    let hi_p_len = hi_pairs.len();
    let total_hi_dims = hi_p_len + s_len;
    let mut digits = [0u8; MAX_SWAR_N];
    let mut hi_wires = [0u64; MAX_SWAR_N];
    let mut wires = [0u64; MAX_SWAR_N];

    loop {
        let mut hi_bits = 0u32;
        for (idx, &c) in hi_pairs.iter().enumerate() {
            let d = digits[idx];
            if d == 0 {
                hi_wires[c.i as usize] = 0;
                hi_wires[c.j as usize] = 0;
            } else if d == 1 {
                hi_wires[c.i as usize] = 0;
                hi_wires[c.j as usize] = !0u64;
                hi_bits |= 1u32 << c.j;
            } else {
                hi_wires[c.i as usize] = !0u64;
                hi_wires[c.j as usize] = !0u64;
                hi_bits |= (1u32 << c.i) | (1u32 << c.j);
            }
        }
        for s_idx in 0..s_len {
            let w = singles[s_idx] as usize;
            if digits[hi_p_len + s_idx] == 0 {
                hi_wires[w] = 0;
            } else {
                hi_wires[w] = !0u64;
                hi_bits |= 1u32 << w;
            }
        }

        for lc in 0..4 {
            wires[..n].copy_from_slice(&hi_wires[..n]);
            for (p, &c) in low_pairs.iter().enumerate() {
                wires[c.i as usize] = tbl.chunks[lc][p][0];
                wires[c.j as usize] = tbl.chunks[lc][p][1];
            }
            for &comp in tail {
                apply_swar_fixed(comp, &mut wires);
            }
            let bad = unsorted_lane_mask(&wires, n) & tbl.masks[lc];
            if bad != 0 {
                let lane = bad.trailing_zeros();
                return Some(reconstruct_l0_ce(hi_bits, low_pairs, tbl, lc, lane));
            }
        }

        // Advance mixed-radix odometer (base 3 for hi_pairs, base 2 for singles).
        let mut carry = true;
        for idx in 0..total_hi_dims {
            if !carry {
                break;
            }
            let radix = if idx < hi_p_len { 3 } else { 2 };
            digits[idx] += 1;
            if digits[idx] < radix {
                carry = false;
            } else {
                digits[idx] = 0;
            }
        }
        if carry {
            break;
        }
    }
    None
}

/// Fused single-pass exact SWAR validity check + dead-comparator detection using `L0` reduction.
///
/// If valid (`None`), `ever_swapped[k]` is `true` iff `comparators[k]` swaps on at least one of
/// the `2^n` inputs. If invalid (`Some(ce)`), returns immediately with a genuine counterexample
/// (`ever_swapped` contents are unspecified on error).
pub fn verify_l0_reduced_and_find_dead(
    n: usize,
    comparators: &[Comparator],
    ever_swapped: &mut [bool],
) -> Option<u32> {
    debug_assert_eq!(ever_swapped.len(), comparators.len());
    if n <= 1 {
        ever_swapped.fill(false);
        return None;
    }
    debug_assert!(n <= MAX_SWAR_N);
    let (l0_len, pairs, p_len, singles, s_len) = extract_disjoint_l0(n, comparators);
    if p_len < 5 {
        return verify_and_find_dead_full(n, comparators, ever_swapped);
    }

    // Every comparator in a disjoint first layer swaps on input (1 << c.i).
    ever_swapped[..l0_len].fill(true);
    ever_swapped[l0_len..].fill(false);

    let tbl = base3_table_5();
    let tail = &comparators[l0_len..];
    let tail_swapped = &mut ever_swapped[l0_len..];
    let hi_pairs = &pairs[5..p_len];
    let low_pairs = &pairs[..5];
    let hi_p_len = hi_pairs.len();
    let total_hi_dims = hi_p_len + s_len;
    let mut digits = [0u8; MAX_SWAR_N];
    let mut hi_wires = [0u64; MAX_SWAR_N];
    let mut wires = [0u64; MAX_SWAR_N];
    let mut live_count = 0usize;
    let tail_len = tail.len();

    loop {
        let mut hi_bits = 0u32;
        for (idx, &c) in hi_pairs.iter().enumerate() {
            let d = digits[idx];
            if d == 0 {
                hi_wires[c.i as usize] = 0;
                hi_wires[c.j as usize] = 0;
            } else if d == 1 {
                hi_wires[c.i as usize] = 0;
                hi_wires[c.j as usize] = !0u64;
                hi_bits |= 1u32 << c.j;
            } else {
                hi_wires[c.i as usize] = !0u64;
                hi_wires[c.j as usize] = !0u64;
                hi_bits |= (1u32 << c.i) | (1u32 << c.j);
            }
        }
        for s_idx in 0..s_len {
            let w = singles[s_idx] as usize;
            if digits[hi_p_len + s_idx] == 0 {
                hi_wires[w] = 0;
            } else {
                hi_wires[w] = !0u64;
                hi_bits |= 1u32 << w;
            }
        }

        for lc in 0..4 {
            wires[..n].copy_from_slice(&hi_wires[..n]);
            for (p, &c) in low_pairs.iter().enumerate() {
                wires[c.i as usize] = tbl.chunks[lc][p][0];
                wires[c.j as usize] = tbl.chunks[lc][p][1];
            }
            let mask = tbl.masks[lc];
            if live_count < tail_len {
                for (k, &comp) in tail.iter().enumerate() {
                    let i = comp.i as usize;
                    let j = comp.j as usize;
                    let a = wires[i];
                    let b = wires[j];
                    if !tail_swapped[k] && ((a & !b) & mask) != 0 {
                        tail_swapped[k] = true;
                        live_count += 1;
                    }
                    wires[i] = a & b;
                    wires[j] = a | b;
                }
            } else {
                for &comp in tail {
                    apply_swar_fixed(comp, &mut wires);
                }
            }
            let bad = unsorted_lane_mask(&wires, n) & mask;
            if bad != 0 {
                let lane = bad.trailing_zeros();
                return Some(reconstruct_l0_ce(hi_bits, low_pairs, tbl, lc, lane));
            }
        }

        let mut carry = true;
        for idx in 0..total_hi_dims {
            if !carry {
                break;
            }
            let radix = if idx < hi_p_len { 3 } else { 2 };
            digits[idx] += 1;
            if digits[idx] < radix {
                carry = false;
            } else {
                digits[idx] = 0;
            }
        }
        if carry {
            break;
        }
    }
    None
}

/// Fast zero-allocation early-exit SWAR check returning `None` iff ALL `2^n` inputs sort,
/// or `Some(first_failing_input)` on the first failing chunk.
#[inline]
pub fn verify_slice_fast_or_ce(n: usize, comparators: &[Comparator]) -> Option<u32> {
    if n <= 1 {
        return None;
    }
    debug_assert!(n <= MAX_SWAR_N);
    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        for &comp in comparators {
            apply_swar_fixed(comp, &mut wires);
        }
        let bad = unsorted_lane_mask(&wires, n) & valid_mask;
        if bad != 0 {
            return Some(((chunk << 6) | bad.trailing_zeros() as u64) as u32);
        }
    }
    None
}

/// Fused literal `2^n` validity check + dead-comparator detection.
fn verify_and_find_dead_full(
    n: usize,
    comparators: &[Comparator],
    ever_swapped: &mut [bool],
) -> Option<u32> {
    ever_swapped.fill(false);
    if n <= 1 {
        return None;
    }
    debug_assert!(n <= MAX_SWAR_N);
    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];
    let mut live_count = 0usize;
    let total_len = comparators.len();

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        if live_count < total_len {
            for (k, &comp) in comparators.iter().enumerate() {
                let i = comp.i as usize;
                let j = comp.j as usize;
                let a = wires[i];
                let b = wires[j];
                if !ever_swapped[k] && ((a & !b) & valid_mask) != 0 {
                    ever_swapped[k] = true;
                    live_count += 1;
                }
                wires[i] = a & b;
                wires[j] = a | b;
            }
        } else {
            for &comp in comparators {
                apply_swar_fixed(comp, &mut wires);
            }
        }
        let bad = unsorted_lane_mask(&wires, n) & valid_mask;
        if bad != 0 {
            return Some(((chunk << 6) | bad.trailing_zeros() as u64) as u32);
        }
    }
    None
}

/// Fast zero-allocation early-exit SWAR check returning `true` iff ALL `2^n` inputs sort.
#[inline]
pub fn verify_slice_fast(n: usize, comparators: &[Comparator]) -> bool {
    verify_slice_fast_or_ce(n, comparators).is_none()
}

/// Counts exact number of unsorted inputs across all `2^n` vectors (zero heap allocation).
pub fn count_unsorted_swar(n: usize, comparators: &[Comparator]) -> u64 {
    count_unsorted_swar_with_max(n, comparators, u64::MAX)
}

/// Counts unsorted inputs across `2^n`, stopping early once `count >= early_stop`.
pub fn count_unsorted_swar_with_max(n: usize, comparators: &[Comparator], early_stop: u64) -> u64 {
    if n <= 1 {
        return 0;
    }
    debug_assert!(n <= MAX_SWAR_N);
    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];
    let mut count = 0u64;

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        for &comp in comparators {
            comp.apply_swar(&mut wires);
        }
        let bad = unsorted_lane_mask(&wires, n) & valid_mask;
        count += bad.count_ones() as u64;
        if count >= early_stop {
            return count;
        }
    }
    count
}

/// Computes an exact Hamming-weighted error across all `2^n` inputs.
///
/// For each input, adds `1` per inverted pair `(out[k]=1, out[k+1]=0)` — strictly smoother
/// than binary unsorted count for local search / simulated annealing.
pub fn count_adjacent_inversions_swar(n: usize, comparators: &[Comparator]) -> u64 {
    if n <= 1 {
        return 0;
    }
    debug_assert!(n <= MAX_SWAR_N);
    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];
    let mut total = 0u64;

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        for &comp in comparators {
            comp.apply_swar(&mut wires);
        }
        for k in 0..(n - 1) {
            total += ((wires[k] & !wires[k + 1]) & valid_mask).count_ones() as u64;
        }
    }
    total
}

/// Collects up to `max_examples` failing 0-1 input vectors using SWAR bit-slicing.
pub fn collect_failing_inputs(net: &Network, max_examples: usize) -> Vec<u32> {
    collect_failing_inputs_comparators(net.n, &net.comparators, max_examples)
}

/// Collects up to `max_examples` failing 0-1 input vectors for a comparator slice.
pub fn collect_failing_inputs_comparators(
    n: usize,
    comparators: &[Comparator],
    max_examples: usize,
) -> Vec<u32> {
    if max_examples == 0 || n <= 1 {
        return Vec::new();
    }
    assert!(n <= MAX_SWAR_N, "SWAR verifier supports n <= {MAX_SWAR_N}, got {n}");
    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];
    let mut out = Vec::with_capacity(max_examples.min(1024));

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        for &comp in comparators {
            comp.apply_swar(&mut wires);
        }
        let mut bad = unsorted_lane_mask(&wires, n) & valid_mask;
        while bad != 0 {
            let lane = bad.trailing_zeros();
            bad &= bad - 1;
            out.push(((chunk << 6) | lane as u64) as u32);
            if out.len() >= max_examples {
                return out;
            }
        }
    }
    out
}

/// Collects up to `max_examples` failing 0-1 vectors diversified across Hamming weights.
///
/// Ideal for CEGAR rounds: avoids flooding the SAT solver with clustered low-integer vectors.
pub fn collect_failing_inputs_diverse(
    n: usize,
    comparators: &[Comparator],
    max_examples: usize,
) -> Vec<u32> {
    if max_examples == 0 || n <= 1 {
        return Vec::new();
    }
    if max_examples == 1 {
        return verify_slice_fast_or_ce(n, comparators).into_iter().collect();
    }
    verify_and_sample_failures(n, comparators, max_examples).1
}

/// Scan the entire input space unless failure is established and all buckets
/// are full. CEGAR needs the first failure in input order for its fallback,
/// which can differ from the first sample in Hamming-weight order.
pub(crate) fn verify_and_sample_failures(
    n: usize,
    comparators: &[Comparator],
    max_examples: usize,
) -> (Option<u32>, Vec<u32>) {
    assert!(max_examples >= 2);
    for &c in comparators {
        assert!(c.is_valid(n), "invalid comparator {c} for n={n}");
    }
    if n <= 1 {
        return (None, Vec::new());
    }
    let mut first = None;
    assert!(n <= MAX_SWAR_N, "SWAR verifier supports n <= {MAX_SWAR_N}, got {n}");
    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let valid_mask = if n >= 6 { !0u64 } else { (1u64 << (1usize << n)) - 1 };
    let mut wires = [0u64; MAX_SWAR_N];

    // Bucket failing inputs by Hamming weight, keeping up to `per_bucket` samples per weight.
    let per_bucket = max_examples.max(4);
    let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
    let mut full_buckets = 0usize;
    let max_useful_buckets = n - 1; // weights 0 and n are always sorted

    for chunk in 0..chunks {
        init_chunk_wires(&mut wires, n, chunk);
        for &comp in comparators {
            comp.apply_swar(&mut wires);
        }
        let mut bad = unsorted_lane_mask(&wires, n) & valid_mask;
        if bad != 0 && first.is_none() {
            first = Some(((chunk << 6) | bad.trailing_zeros() as u64) as u32);
        }
        while bad != 0 {
            let lane = bad.trailing_zeros();
            bad &= bad - 1;
            let input = ((chunk << 6) | lane as u64) as u32;
            let w = input.count_ones() as usize;
            let b = &mut buckets[w];
            if b.len() < per_bucket {
                b.push(input);
                if b.len() == per_bucket {
                    full_buckets += 1;
                }
            }
        }
        if full_buckets >= max_useful_buckets {
            break;
        }
    }

    if first.is_none() {
        return (None, Vec::new());
    }

    // Round-robin across Hamming weights, starting from the middle weights (hardest).
    let mut order: Vec<usize> = (1..n).collect();
    let mid = n / 2;
    order.sort_by_key(|&w| w.abs_diff(mid));

    let mut out = Vec::with_capacity(max_examples);
    let mut round = 0usize;
    while out.len() < max_examples {
        let mut added = false;
        for &w in &order {
            if let Some(&v) = buckets[w].get(round) {
                out.push(v);
                added = true;
                if out.len() >= max_examples {
                    return (first, out);
                }
            }
        }
        if !added {
            break;
        }
        round += 1;
    }
    (first, out)
}

/// Checks whether a scalar `n`-bit value `x` has non-decreasing bits `b_0 <= b_1 <= ... <= b_{n-1}`.
///
/// Minimal zero-trick reference implementation.
pub fn is_sorted_scalar(x: u64, n: usize) -> bool {
    if n <= 1 {
        return true;
    }
    for k in 0..(n - 1) {
        let lo = (x >> k) & 1;
        let hi = (x >> (k + 1)) & 1;
        if lo > hi {
            return false;
        }
    }
    true
}

/// Minimal, completely independent scalar exhaustive verifier over ALL `2^n` 0-1 inputs.
///
/// Zero bit-sliced tricks, zero pruning, zero symmetry assumptions.
/// Checks `0 <= i < j < n` for every comparator and returns `Err(counterexample)` on the
/// first failing input (or panics on invalid network structure).
pub fn verify_exhaustive_scalar(n: usize, comparators: &[(usize, usize)]) -> Result<(), u32> {
    assert!(n <= 63, "scalar verifier supports n <= 63, got {n}");
    for &(i, j) in comparators {
        assert!(
            i < j && j < n,
            "invalid comparator ({i}, {j}) for n={n}: requires 0 <= i < j < n"
        );
    }
    let total = 1u64 << n;
    for x in 0..total {
        let mut v = x;
        for &(i, j) in comparators {
            let bi = (v >> i) & 1;
            let bj = (v >> j) & 1;
            if bi == 1 && bj == 0 {
                v &= !(1u64 << i);
                v |= 1u64 << j;
            }
        }
        if !is_sorted_scalar(v, n) {
            return Err(x as u32);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cegar_preserves_first_failure_and_weight_order() {
        // The middle weight is sampled first, but the fallback must be input 1.
        assert_eq!(
            verify_and_sample_failures(4, &[], 4),
            (Some(1), vec![3, 1, 7, 5])
        );
        let net = crate::baselines::builtin_network(10).unwrap();
        assert_eq!(verify_and_sample_failures(10, &net.comparators, 64), (None, vec![]));
        for i in 0..net.size() {
            let mut gates = net.comparators.clone();
            gates.remove(i);
            let expected = verify_exhaustive_swar_comparators(10, &gates);
            let (first, samples) = verify_and_sample_failures(10, &gates, 64);
            assert_eq!(first, expected.first_counterexample);
            assert_eq!(samples.len(), expected.unsorted_count.min(64) as usize);
        }
    }

    #[test]
    fn test_swar_matches_scalar_valid_and_invalid() {
        // Optimal N=4 (5 CEs, depth 3).
        let valid = Network::from_pairs(4, &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]);
        let res = verify_exhaustive_swar(&valid);
        assert!(res.valid);
        assert_eq!(res.unsorted_count, 0);
        assert_eq!(res.total_inputs, 16);
        assert_eq!(res.depth, 3);
        assert!(verify_slice_fast(valid.n, &valid.comparators));
        assert_eq!(verify_exhaustive_scalar(4, &valid.as_pairs()), Ok(()));

        // Drop the last comparator (1,2) -> fails on several inputs.
        let broken = Network::from_pairs(4, &[(0, 2), (1, 3), (0, 1), (2, 3)]);
        let res_b = verify_exhaustive_swar(&broken);
        assert!(!res_b.valid);
        assert!(res_b.unsorted_count > 0);
        assert!(!verify_slice_fast(broken.n, &broken.comparators));

        // Exact unsorted count must match brute-force scalar count.
        let mut scalar_unsorted = 0u64;
        for x in 0..16u32 {
            if !is_sorted_scalar(broken.apply_scalar(x) as u64, 4) {
                scalar_unsorted += 1;
            }
        }
        assert_eq!(res_b.unsorted_count, scalar_unsorted);
        assert!(verify_exhaustive_scalar(4, &broken.as_pairs()).is_err());
    }

    #[test]
    fn test_swar_matches_scalar_n8_and_diverse_ce() {
        // Batcher odd-even mergesort / known optimal N=8 (19 CEs, depth 6).
        let net8 = Network::from_pairs(
            8,
            &[
                (0, 2), (1, 3), (4, 6), (5, 7),
                (0, 4), (1, 5), (2, 6), (3, 7),
                (0, 1), (2, 3), (4, 5), (6, 7),
                (2, 4), (3, 5),
                (1, 4), (3, 6),
                (1, 2), (3, 4), (5, 6),
            ],
        );
        let res = verify_exhaustive_swar(&net8);
        assert!(res.valid);
        assert_eq!(res.total_inputs, 256);
        assert_eq!(verify_exhaustive_scalar(8, &net8.as_pairs()), Ok(()));

        // Remove one comparator and verify exact agreement with scalar counterexamples.
        let mut pairs = net8.as_pairs();
        pairs.pop();
        let broken = Network::from_pairs(8, &pairs);
        let ce = collect_failing_inputs(&broken, 100);
        let diverse = collect_failing_inputs_diverse(8, &broken.comparators, 10);
        assert!(!ce.is_empty());
        assert!(!diverse.is_empty());
        for &x in ce.iter().chain(diverse.iter()) {
            assert!(!is_sorted_scalar(broken.apply_scalar(x) as u64, 8));
        }

        let mut scalar_unsorted = 0u64;
        for x in 0..256u32 {
            if !is_sorted_scalar(broken.apply_scalar(x) as u64, 8) {
                scalar_unsorted += 1;
            }
        }
        assert_eq!(count_unsorted_swar(8, &broken.comparators), scalar_unsorted);
    }

    #[test]
    fn test_swar_n_less_than_6_and_n_10() {
        let net2 = Network::from_pairs(2, &[(0, 1)]);
        assert!(verify_exhaustive_swar(&net2).valid);
        assert_eq!(verify_exhaustive_scalar(2, &net2.as_pairs()), Ok(()));

        let broken3 = Network::from_pairs(3, &[(0, 1)]);
        let res3 = verify_exhaustive_swar(&broken3);
        assert!(!res3.valid);
        assert_eq!(res3.total_inputs, 8);
        let mut sc = 0u64;
        for x in 0..8u32 {
            if !is_sorted_scalar(broken3.apply_scalar(x) as u64, 3) {
                sc += 1;
            }
        }
        assert_eq!(res3.unsorted_count, sc);
    }

    #[test]
    fn test_l0_reduced_matches_exhaustive_and_find_dead() {
        let entries = crate::baselines::load_known_best_json(std::path::Path::new("baselines/known_best.json"))
            .expect("known_best.json must exist");
        let mut nets: Vec<Network> = vec![crate::baselines::builtin_network(10).expect("builtin N=10 exists")];
        for target_n in [11usize, 12, 14] {
            if let Some(entry) = entries.iter().find(|e| e.n == target_n) {
                nets.push(entry.network.clone());
            }
        }
        assert!(nets.len() >= 3, "expected N=10 plus at least 2 known_best networks");

        for net in &nets {
            let n = net.n;
            let mut ever_l0 = vec![false; net.comparators.len()];
            let mut ever_full = vec![false; net.comparators.len()];
            assert_eq!(verify_l0_reduced_or_ce(n, &net.comparators), None);
            assert_eq!(verify_l0_reduced_and_find_dead(n, &net.comparators, &mut ever_l0), None);
            assert_eq!(verify_and_find_dead_full(n, &net.comparators, &mut ever_full), None);
            assert_eq!(ever_l0, ever_full, "ever_swapped mismatch on valid N={n}");

            // Append a duplicate comparator (strictly dead) and verify identical dead detection.
            let mut with_dead = net.comparators.clone();
            with_dead.push(Comparator::new(0, 1));
            let mut d_l0 = vec![false; with_dead.len()];
            let mut d_full = vec![false; with_dead.len()];
            assert_eq!(verify_l0_reduced_and_find_dead(n, &with_dead, &mut d_l0), None);
            assert_eq!(verify_and_find_dead_full(n, &with_dead, &mut d_full), None);
            assert_eq!(d_l0, d_full, "dead gate mismatch on N={n}");
            assert!(!d_l0[with_dead.len() - 1], "appended duplicate must be dead");

            // Break the network and ensure returned counterexample actually fails full network.
            let mut broken = net.comparators.clone();
            broken.pop();
            let ce = verify_l0_reduced_or_ce(n, &broken).expect("broken network must fail");
            assert!(!is_sorted_scalar(crate::network::apply_comparators_u32(&broken, ce) as u64, n));
            let mut b_swapped = vec![false; broken.len()];
            let ce2 = verify_l0_reduced_and_find_dead(n, &broken, &mut b_swapped)
                .expect("broken network must fail in fused check");
            assert!(!is_sorted_scalar(crate::network::apply_comparators_u32(&broken, ce2) as u64, n));
        }
    }
}
