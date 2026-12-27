//! Fast bit-sliced `O(P)` extraction, SWAR entry-set/suffix filtering,
//! and principled CEGAR counterexample batch selection.
//!
//! Designed for zero redundant heap allocations across CEGAR rounds on `N = 14..20`.

use std::collections::HashSet;

use crate::network::{
    Comparator, MAX_BITSET_N, MAX_SWAR_N, OutputBitset, SWAR_BASIS, is_sorted_bits,
};
use crate::verifier::{base3_table_5, extract_disjoint_l0};

/// Result of SWAR dead-on-entry / constant-wire analysis over `O(P)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryAnalysis {
    pub const_wires: Vec<Option<bool>>,
    pub pair_fires: Vec<(Comparator, bool)>,
}

/// Configuration for [`CegarSelector::select_batch`].
#[derive(Clone, Debug)]
pub struct BatchSelectConfig {
    pub max_count: usize,
    /// Strongly prefer minimal failing witnesses (fewest adjacent inversions after `after_net`).
    pub prefer_minimal_inversions: bool,
    /// When `true` (e.g., self-dual synthesis), avoid spending batch slots on `dual(v)` of
    /// an already-selected vector.
    pub skip_duals_of_selected: bool,
    /// Cap on the candidate working pool scanned during farthest-first scoring.
    pub sample_work_cap: usize,
}

impl Default for BatchSelectConfig {
    fn default() -> Self {
        Self {
            max_count: 24,
            prefer_minimal_inversions: false,
            skip_duals_of_selected: false,
            sample_work_cap: 512,
        }
    }
}

/// Simple deterministic SplitMix64 PRNG (zero external deps).
#[derive(Clone, Debug)]
struct LocalRng {
    state: u64,
}

impl LocalRng {
    #[inline]
    fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            ((self.next_u64() as u128 * bound as u128) >> 64) as usize
        }
    }
}

/// Transposes 8 bit-sliced wire planes (`64` lanes) into 8 `u64`s where byte `g`
/// (bits `8*g..8*g+8`) of `out[r]` holds rows `0..8` of lane `8*g + r`.
#[inline]
fn transpose_8x64(mut a: [u64; 8]) -> [u64; 8] {
    const M1: u64 = 0xAAAA_AAAA_AAAA_AAAA;
    let t = (a[0] ^ (a[1] << 1)) & M1;
    a[0] ^= t;
    a[1] ^= t >> 1;
    let t = (a[2] ^ (a[3] << 1)) & M1;
    a[2] ^= t;
    a[3] ^= t >> 1;
    let t = (a[4] ^ (a[5] << 1)) & M1;
    a[4] ^= t;
    a[5] ^= t >> 1;
    let t = (a[6] ^ (a[7] << 1)) & M1;
    a[6] ^= t;
    a[7] ^= t >> 1;

    const M2: u64 = 0xCCCC_CCCC_CCCC_CCCC;
    let t = (a[0] ^ (a[2] << 2)) & M2;
    a[0] ^= t;
    a[2] ^= t >> 2;
    let t = (a[1] ^ (a[3] << 2)) & M2;
    a[1] ^= t;
    a[3] ^= t >> 2;
    let t = (a[4] ^ (a[6] << 2)) & M2;
    a[4] ^= t;
    a[6] ^= t >> 2;
    let t = (a[5] ^ (a[7] << 2)) & M2;
    a[5] ^= t;
    a[7] ^= t >> 2;

    const M3: u64 = 0xF0F0_F0F0_F0F0_F0F0;
    let t = (a[0] ^ (a[4] << 4)) & M3;
    a[0] ^= t;
    a[4] ^= t >> 4;
    let t = (a[1] ^ (a[5] << 4)) & M3;
    a[1] ^= t;
    a[5] ^= t >> 4;
    let t = (a[2] ^ (a[6] << 4)) & M3;
    a[2] ^= t;
    a[6] ^= t >> 4;
    let t = (a[3] ^ (a[7] << 4)) & M3;
    a[3] ^= t;
    a[7] ^= t >> 4;
    a
}

/// Branchless transpose of `n <= 22` 64-lane wire words into `out[0..64]`.
#[inline]
fn transpose_64xn_to_u32(wires: &[u64; MAX_SWAR_N], n: usize, out: &mut [u32; 64]) {
    let g0 = transpose_8x64([
        wires[0], wires[1], wires[2], wires[3], wires[4], wires[5], wires[6], wires[7],
    ]);
    for r in 0..8 {
        let mut x = g0[r];
        for g in 0..8 {
            out[g * 8 + r] = (x & 0xFF) as u32;
            x >>= 8;
        }
    }
    if n > 8 {
        let g1 = transpose_8x64([
            wires[8], wires[9], wires[10], wires[11], wires[12], wires[13], wires[14], wires[15],
        ]);
        for r in 0..8 {
            let mut x = g1[r];
            for g in 0..8 {
                out[g * 8 + r] |= ((x & 0xFF) as u32) << 8;
                x >>= 8;
            }
        }
    }
    if n > 16 {
        let g2 = transpose_8x64([
            wires[16], wires[17], wires[18], wires[19], wires[20], wires[21], 0, 0,
        ]);
        for r in 0..8 {
            let mut x = g2[r];
            for g in 0..8 {
                out[g * 8 + r] |= ((x & 0xFF) as u32) << 16;
                x >>= 8;
            }
        }
    }
}

#[inline]
fn dual_vec(n: usize, v: u32) -> u32 {
    if n == 0 {
        return 0;
    }
    let mask = if n >= 32 { !0u32 } else { (1u32 << n) - 1 };
    let rev = v.reverse_bits() >> (32 - n);
    (!rev) & mask
}

#[inline]
fn inversion_mask(y: u32, n: usize) -> u32 {
    if n <= 1 {
        return 0;
    }
    let mask = if n >= 32 { !0u32 } else { (1u32 << n) - 1 };
    (y & !(y >> 1)) & (mask >> 1)
}

#[inline]
fn propagate_u32_branchless(comps: &[Comparator], mut x: u32) -> u32 {
    for &c in comps {
        let i = c.i as usize;
        let j = c.j as usize;
        let swap = ((x >> i) & 1) & !((x >> j) & 1);
        x ^= (swap << i) | (swap << j);
    }
    x
}

/// Reusable scratch engine for fast `O(P)` extraction, SWAR suffix/entry analysis,
/// and principled CEGAR counterexample batch selection.
pub struct CegarSelector {
    op_bitset: OutputBitset,
    // The bitset itself is the cache value. None until a prefix has been evaluated.
    cached_prefix: Option<Vec<Comparator>>,
    // Reusable buffers for `select_batch`.
    avail: Vec<u32>,
    inv_masks: Vec<u32>,
    inv_counts: Vec<u8>,
    min_dist: Vec<u32>,
    chosen_flag: Vec<bool>,
    local_seen: HashSet<u32>,
}

impl Default for CegarSelector {
    fn default() -> Self {
        Self::new()
    }
}

impl CegarSelector {
    pub fn new() -> Self {
        Self {
            op_bitset: OutputBitset::new(0),
            cached_prefix: None,
            avail: Vec::new(),
            inv_masks: Vec::new(),
            inv_counts: Vec::new(),
            min_dist: Vec::new(),
            chosen_flag: Vec::new(),
            local_seen: HashSet::new(),
        }
    }

    /// Resizes (if needed) and clears the internal `OutputBitset`.
    #[inline]
    fn reset_bitset(&mut self, n: usize) {
        assert!(
            n <= MAX_BITSET_N,
            "CegarSelector supports n <= {MAX_BITSET_N}, got {n}"
        );
        let words = (1usize << n).div_ceil(64);
        if self.op_bitset.n != n || self.op_bitset.bits.len() != words {
            self.op_bitset = OutputBitset::new(n);
        } else {
            self.op_bitset.bits.fill(0);
        }
    }

    /// Extracts the exact surviving output bitset `O(P)` after applying `prefix` to all `2^n` inputs.
    ///
    /// Uses exact leading-disjoint-`L0` image reduction (`3^P * 2^(n-2P)` vs `2^n`, up to 17x fewer
    /// chunks on `N=20`) combined with branchless 64x8 butterfly transpose.
    pub fn extract_output_bitset(&mut self, n: usize, prefix: &[Comparator]) -> &OutputBitset {
        // Knuth variants change the suffix only. Always re-evaluate suffix failures.
        if self.op_bitset.n == n && self.cached_prefix.as_deref() == Some(prefix) {
            return &self.op_bitset;
        }
        let mut key = self.cached_prefix.take().unwrap_or_default();
        self.compute_output_bitset(n, prefix);
        key.clear();
        key.extend_from_slice(prefix);
        self.cached_prefix = Some(key);
        &self.op_bitset
    }

    fn compute_output_bitset(&mut self, n: usize, prefix: &[Comparator]) {
        self.reset_bitset(n);
        if n == 0 {
            self.op_bitset.insert(0);
            return;
        }

        let (l0_len, pairs, p_len, singles, s_len) = extract_disjoint_l0(n, prefix);
        let mut out = [0u32; 64];

        if p_len >= 5 {
            let tbl = base3_table_5();
            let tail = &prefix[l0_len..];
            let hi_pairs = &pairs[5..p_len];
            let low_pairs = &pairs[..5];
            let hi_p_len = hi_pairs.len();
            let total_hi_dims = hi_p_len + s_len;
            let mut digits = [0u8; MAX_SWAR_N];
            let mut hi_wires = [0u64; MAX_SWAR_N];
            let mut wires = [0u64; MAX_SWAR_N];

            loop {
                for (idx, &c) in hi_pairs.iter().enumerate() {
                    let d = digits[idx];
                    if d == 0 {
                        hi_wires[c.i as usize] = 0;
                        hi_wires[c.j as usize] = 0;
                    } else if d == 1 {
                        hi_wires[c.i as usize] = 0;
                        hi_wires[c.j as usize] = !0u64;
                    } else {
                        hi_wires[c.i as usize] = !0u64;
                        hi_wires[c.j as usize] = !0u64;
                    }
                }
                for s_idx in 0..s_len {
                    let w = singles[s_idx] as usize;
                    hi_wires[w] = if digits[hi_p_len + s_idx] == 0 { 0 } else { !0u64 };
                }

                for lc in 0..4 {
                    wires[..n].copy_from_slice(&hi_wires[..n]);
                    for (p, &c) in low_pairs.iter().enumerate() {
                        wires[c.i as usize] = tbl.chunks[lc][p][0];
                        wires[c.j as usize] = tbl.chunks[lc][p][1];
                    }
                    for &comp in tail {
                        let i = comp.i as usize;
                        let j = comp.j as usize;
                        let a = wires[i];
                        let b = wires[j];
                        wires[i] = a & b;
                        wires[j] = a | b;
                    }
                    // Zero unused high wires so butterfly transpose never leaks garbage bits.
                    if n < 22 {
                        wires[n..22].fill(0);
                    }
                    transpose_64xn_to_u32(&wires, n, &mut out);
                    let lanes = if lc < 3 { 64usize } else { 243 - 192 };
                    for &v in &out[..lanes] {
                        self.op_bitset.insert(v);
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
            return;
        }

        // Standard exact path when fewer than 5 disjoint leading comparators exist.
        let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
        let lanes = if n >= 6 { 64usize } else { 1usize << n };
        let mut wires = [0u64; MAX_SWAR_N];
        for c in 0..chunks {
            let basis_n = n.min(6);
            for w in 0..basis_n {
                wires[w] = SWAR_BASIS[w];
            }
            for w in 6..n {
                wires[w] = 0u64.wrapping_sub((c >> (w - 6)) & 1);
            }
            for &comp in prefix {
                let i = comp.i as usize;
                let j = comp.j as usize;
                let a = wires[i];
                let b = wires[j];
                wires[i] = a & b;
                wires[j] = a | b;
            }
            if n < 22 {
                wires[n..22].fill(0);
            }
            transpose_64xn_to_u32(&wires, n, &mut out);
            for &v in &out[..lanes] {
                self.op_bitset.insert(v);
            }
        }
    }

    /// Extracts exact `O(P)`, the unsorted subset `op_unsorted`, and the subset `failing_ps`
    /// where `fixed_mid_and_suffix(v)` is still unsorted (evaluated 64-wide via SWAR).
    ///
    /// If `fixed_mid_and_suffix` is empty, skips SWAR suffix evaluation and returns an empty
    /// `failing_ps` (fast path for `cegar_sat.rs`).
    pub fn extract_op_and_failing_ps(
        &mut self,
        n: usize,
        prefix: &[Comparator],
        fixed_mid_and_suffix: &[Comparator],
    ) -> (&OutputBitset, Vec<u32>, Vec<u32>) {
        self.extract_output_bitset(n, prefix);
        let mut op_unsorted = Vec::new();
        let mut failing_ps = Vec::new();
        let check_suffix = !fixed_mid_and_suffix.is_empty();

        let mut batch = [0u32; 64];
        let mut batch_len = 0usize;

        for (word_idx, &word) in self.op_bitset.bits.iter().enumerate() {
            let mut w = word;
            let base = (word_idx as u32) << 6;
            while w != 0 {
                let bit = w.trailing_zeros();
                let v = base | bit;
                w &= w - 1;
                if !is_sorted_bits(v as u64, n) {
                    op_unsorted.push(v);
                    if check_suffix {
                        batch[batch_len] = v;
                        batch_len += 1;
                        if batch_len == 64 {
                            flush_suffix_batch(n, fixed_mid_and_suffix, &batch, 64, &mut failing_ps);
                            batch_len = 0;
                        }
                    }
                }
            }
        }
        if check_suffix && batch_len > 0 {
            flush_suffix_batch(n, fixed_mid_and_suffix, &batch, batch_len, &mut failing_ps);
        }
        (&self.op_bitset, op_unsorted, failing_ps)
    }

    /// Analyzes constant wires and dead-on-entry pairs over the unsorted subset of `op_bitset`
    /// using 64-wide SWAR bit-planes with early exit once all pairs fire.
    pub fn analyze_entry_set_swar(
        op_bitset: &OutputBitset,
        active_wires: &[u8],
    ) -> EntryAnalysis {
        let n = op_bitset.n;
        let m = active_wires.len();
        let mut seen_one = 0u32;
        let mut seen_zero = 0u32;
        let mut pair_fires_mask = [0u32; MAX_SWAR_N];
        let mut any_unsorted = false;

        let mut target_mask = [0u32; MAX_SWAR_N];
        let mut remaining_pairs = 0usize;
        for a in 0..m {
            let wi = active_wires[a] as usize;
            for b in (a + 1)..m {
                let wj = active_wires[b] as usize;
                target_mask[wi] |= 1u32 << wj;
                remaining_pairs += 1;
            }
        }
        let all_wires_mask = if n >= 32 { !0u32 } else { (1u32 << n) - 1 };

        let mut planes = [0u64; MAX_SWAR_N];
        let mut batch_len = 0usize;

        'outer: for (word_idx, &word) in op_bitset.bits.iter().enumerate() {
            let mut w = word;
            let base = (word_idx as u32) << 6;
            while w != 0 {
                let bit = w.trailing_zeros();
                let v = base | bit;
                w &= w - 1;
                if is_sorted_bits(v as u64, n) {
                    continue;
                }
                any_unsorted = true;
                seen_one |= v;
                seen_zero |= (!v) & all_wires_mask;
                let lane_bit = 1u64 << batch_len;
                let mut x = v;
                while x != 0 {
                    let wire = x.trailing_zeros() as usize;
                    planes[wire] |= lane_bit;
                    x &= x - 1;
                }
                batch_len += 1;
                if batch_len == 64 {
                    update_pair_fires(
                        active_wires,
                        &planes,
                        &target_mask,
                        &mut pair_fires_mask,
                        &mut remaining_pairs,
                    );
                    planes = [0u64; MAX_SWAR_N];
                    batch_len = 0;
                    if remaining_pairs == 0
                        && seen_one == all_wires_mask
                        && seen_zero == all_wires_mask
                    {
                        break 'outer;
                    }
                }
            }
        }
        if batch_len > 0 {
            update_pair_fires(
                active_wires,
                &planes,
                &target_mask,
                &mut pair_fires_mask,
                &mut remaining_pairs,
            );
        }

        let const_wires: Vec<Option<bool>> = (0..n)
            .map(|i| {
                if !any_unsorted {
                    None
                } else if ((seen_one >> i) & 1) == 0 {
                    Some(false)
                } else if ((seen_zero >> i) & 1) == 0 {
                    Some(true)
                } else {
                    None
                }
            })
            .collect();

        let mut pair_fires = Vec::with_capacity(m * m.saturating_sub(1) / 2);
        for a in 0..m {
            let i = active_wires[a];
            for b in (a + 1)..m {
                let j = active_wires[b];
                let fires = !any_unsorted || ((pair_fires_mask[i as usize] >> j) & 1) != 0;
                pair_fires.push((Comparator::new(i, j), fires));
            }
        }

        EntryAnalysis {
            const_wires,
            pair_fires,
        }
    }

    /// Principled CEGAR counterexample batch selection:
    /// 1. Stratifies across Hamming weights (middle weights first).
    /// 2. Strongly favors **minimal failing witnesses** (smallest adjacent inversion count
    ///    after `after_net`), which yield the tightest unit-propagation cuts in SAT.
    /// 3. Tracks covered adjacent inversion positions via a `u32` bitmask (zero `HashSet` churn).
    /// 4. Breaks ties with farthest-first Hamming distance against already-chosen vectors.
    /// 5. Optionally skips `dual(v)` of already-selected vectors when `skip_duals_of_selected`.
    pub fn select_batch(
        &mut self,
        n: usize,
        candidates: &[u32],
        excluded: &HashSet<u32>,
        cfg: &BatchSelectConfig,
        after_net: Option<&[Comparator]>,
        seed: u64,
    ) -> Vec<u32> {
        let max_count = cfg.max_count;
        if max_count == 0 || candidates.is_empty() || n <= 1 {
            return Vec::new();
        }

        self.avail.clear();
        self.local_seen.clear();
        for &v in candidates {
            if !excluded.contains(&v) && self.local_seen.insert(v) {
                self.avail.push(v);
            }
        }
        if self.avail.is_empty() {
            return Vec::new();
        }

        // Deterministic Fisher-Yates shuffle to eliminate integer-order bias.
        let mut rng = LocalRng::new(seed);
        for i in (1..self.avail.len()).rev() {
            let j = rng.gen_range(i + 1);
            self.avail.swap(i, j);
        }

        let work_cap = cfg
            .sample_work_cap
            .max(max_count.saturating_mul(16))
            .max(512)
            .min(self.avail.len());
        self.avail.truncate(work_cap);

        let len = self.avail.len();
        self.inv_masks.clear();
        self.inv_counts.clear();
        self.min_dist.clear();
        self.chosen_flag.clear();
        self.inv_masks.reserve(len);
        self.inv_counts.reserve(len);
        self.min_dist.resize(len, n as u32);
        self.chosen_flag.resize(len, false);

        for &v in &self.avail {
            let y = match after_net {
                Some(net) => propagate_u32_branchless(net, v),
                None => v,
            };
            let mask = inversion_mask(y, n);
            self.inv_masks.push(mask);
            self.inv_counts.push(mask.count_ones() as u8);
        }

        // If `avail` already fits inside `max_count` and we don't need to strip duals, return sorted by minimal inversions.
        if len <= max_count && !cfg.skip_duals_of_selected {
            let mut idxs: Vec<usize> = (0..len).collect();
            idxs.sort_by_key(|&i| (self.inv_counts[i], self.avail[i]));
            return idxs.into_iter().map(|i| self.avail[i]).collect();
        }

        let mut chosen = Vec::with_capacity(max_count);
        let mut covered_invs = 0u32;
        let mut skipped_duals: HashSet<u32> = if cfg.skip_duals_of_selected {
            HashSet::with_capacity(max_count)
        } else {
            HashSet::new()
        };

        // Pass 1: one best representative per Hamming weight, middle weights first.
        let mut weight_order: Vec<usize> = (1..n).collect();
        let mid = n / 2;
        weight_order.sort_by_key(|&w| w.abs_diff(mid));

        for &target_w in &weight_order {
            if chosen.len() >= max_count {
                break;
            }
            let mut best_idx: Option<usize> = None;
            let mut best_key = (0u32, 0u32, 0u32); // (new_inv_score, min_inv_bonus, dist)
            for idx in 0..len {
                if self.chosen_flag[idx] {
                    continue;
                }
                let v = self.avail[idx];
                if cfg.skip_duals_of_selected && skipped_duals.contains(&v) {
                    continue;
                }
                if v.count_ones() as usize != target_w {
                    continue;
                }
                let new_invs = (self.inv_masks[idx] & !covered_invs).count_ones();
                let inv_bonus = if cfg.prefer_minimal_inversions {
                    n.saturating_sub(self.inv_counts[idx] as usize) as u32
                } else {
                    0
                };
                let key = (new_invs, inv_bonus, self.min_dist[idx]);
                if best_idx.is_none() || key > best_key {
                    best_idx = Some(idx);
                    best_key = key;
                }
            }
            if let Some(idx) = best_idx {
                self.accept_selected(
                    n,
                    idx,
                    cfg.skip_duals_of_selected,
                    &mut chosen,
                    &mut covered_invs,
                    &mut skipped_duals,
                );
            }
        }

        // Pass 2: greedy coverage of uncovered inversion positions + minimal-witness bonus
        // + farthest-first Hamming distance.
        while chosen.len() < max_count {
            let mut best_idx: Option<usize> = None;
            let mut best_score = u32::MIN;
            for idx in 0..len {
                if self.chosen_flag[idx] {
                    continue;
                }
                let v = self.avail[idx];
                if cfg.skip_duals_of_selected && skipped_duals.contains(&v) {
                    continue;
                }
                let new_invs = (self.inv_masks[idx] & !covered_invs).count_ones();
                let min_bonus = if cfg.prefer_minimal_inversions {
                    match self.inv_counts[idx] {
                        1 => 9,
                        2 => 6,
                        3 => 3,
                        _ => 0,
                    }
                } else {
                    0
                };
                let score = new_invs * 3 + self.min_dist[idx] * 2 + min_bonus;
                if best_idx.is_none() || score > best_score {
                    best_idx = Some(idx);
                    best_score = score;
                }
            }
            let Some(idx) = best_idx else {
                break;
            };
            self.accept_selected(
                n,
                idx,
                cfg.skip_duals_of_selected,
                &mut chosen,
                &mut covered_invs,
                &mut skipped_duals,
            );
        }

        chosen
    }

    #[inline]
    fn accept_selected(
        &mut self,
        n: usize,
        idx: usize,
        skip_duals: bool,
        chosen: &mut Vec<u32>,
        covered_invs: &mut u32,
        skipped_duals: &mut HashSet<u32>,
    ) {
        let v = self.avail[idx];
        self.chosen_flag[idx] = true;
        chosen.push(v);
        *covered_invs |= self.inv_masks[idx];
        if skip_duals {
            skipped_duals.insert(dual_vec(n, v));
        }
        for i in 0..self.avail.len() {
            if !self.chosen_flag[i] {
                let d = (self.avail[i] ^ v).count_ones();
                if d < self.min_dist[i] {
                    self.min_dist[i] = d;
                }
            }
        }
    }
}

#[inline]
fn flush_suffix_batch(
    n: usize,
    suffix: &[Comparator],
    batch: &[u32; 64],
    count: usize,
    out: &mut Vec<u32>,
) {
    let mut wires = [0u64; MAX_SWAR_N];
    for (lane, &v) in batch[..count].iter().enumerate() {
        let bit = 1u64 << lane;
        let mut x = v;
        while x != 0 {
            let w = x.trailing_zeros() as usize;
            wires[w] |= bit;
            x &= x - 1;
        }
    }
    for &c in suffix {
        let i = c.i as usize;
        let j = c.j as usize;
        let a = wires[i];
        let b = wires[j];
        wires[i] = a & b;
        wires[j] = a | b;
    }
    let valid_mask = if count == 64 { !0u64 } else { (1u64 << count) - 1 };
    let mut bad = 0u64;
    for k in 0..n.saturating_sub(1) {
        bad |= wires[k] & !wires[k + 1];
    }
    bad &= valid_mask;
    while bad != 0 {
        let lane = bad.trailing_zeros() as usize;
        bad &= bad - 1;
        out.push(batch[lane]);
    }
}

#[inline]
fn update_pair_fires(
    active_wires: &[u8],
    planes: &[u64; MAX_SWAR_N],
    target_mask: &[u32; MAX_SWAR_N],
    pair_fires_mask: &mut [u32; MAX_SWAR_N],
    remaining_pairs: &mut usize,
) {
    let m = active_wires.len();
    for a in 0..m {
        let wi = active_wires[a] as usize;
        let mut rem = target_mask[wi] & !pair_fires_mask[wi];
        if rem == 0 {
            continue;
        }
        let pi = planes[wi];
        while rem != 0 {
            let wj = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if (pi & !planes[wj]) != 0 {
                pair_fires_mask[wi] |= 1u32 << wj;
                *remaining_pairs -= 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::network::{output_bitset_of_comparators, suffix_is_sorted};

    #[test]
    fn test_transpose_64xn_matches_scalar() {
        let mut rng = LocalRng::new(0x1234_5678_9ABC_DEF0);
        for n in [1usize, 4, 8, 9, 14, 16, 17, 20, 22] {
            let mut wires = [0u64; MAX_SWAR_N];
            for w in 0..n {
                wires[w] = rng.next_u64();
            }
            let mut out = [0u32; 64];
            transpose_64xn_to_u32(&wires, n, &mut out);
            for lane in 0..64 {
                let mut expected = 0u32;
                for w in 0..n {
                    if ((wires[w] >> lane) & 1) != 0 {
                        expected |= 1u32 << w;
                    }
                }
                assert_eq!(out[lane], expected, "mismatch at n={n}, lane={lane}");
            }
        }
    }

    #[test]
    fn cached_prefix_respects_width_order_and_suffix() {
        let mut sel = CegarSelector::new();
        let a = Comparator { i: 0, j: 1 };
        let b = Comparator { i: 1, j: 2 };
        for (n, prefix) in [(3, [a, b]), (4, [a, b]), (4, [b, a]), (3, [a, b])] {
            let expected = output_bitset_of_comparators(n, &prefix);
            for suffix in [[a], [b]] {
                let (op, unsorted, failures) = sel.extract_op_and_failing_ps(n, &prefix, &suffix);
                assert_eq!(op, &expected);
                let reference: Vec<_> = unsorted.into_iter()
                    .filter(|&v| !suffix_is_sorted(n, &suffix, v))
                    .collect();
                assert_eq!(failures, reference);
            }
        }
        assert_eq!(sel.extract_output_bitset(3, &[]), &output_bitset_of_comparators(3, &[]));
    }

    #[test]
    fn test_fast_op_and_failing_ps_match_reference() {
        let mut sel = CegarSelector::new();
        let entries = crate::baselines::load_known_best_json(std::path::Path::new("baselines/known_best.json"))
            .expect("known_best.json must exist");
        let mut nets: Vec<crate::network::Network> = [6usize, 8, 10]
            .into_iter()
            .map(|n| crate::baselines::builtin_network(n).expect("builtin exists"))
            .collect();
        if let Some(e12) = entries.iter().find(|e| e.n == 12) {
            nets.push(e12.network.clone());
        }
        for net in &nets {
            let n = net.n;
            let mid = net.comparators.len() / 2;
            let prefix = &net.comparators[..mid];
            let suffix = &net.comparators[(mid + 2).min(net.comparators.len())..];

            let ref_op = output_bitset_of_comparators(n, prefix);
            let (fast_op, op_unsorted, failing_ps) =
                sel.extract_op_and_failing_ps(n, prefix, suffix);
            assert_eq!(fast_op, &ref_op, "O(P) bitset mismatch on n={n}");

            let ref_unsorted: Vec<u32> = ref_op
                .to_vec()
                .into_iter()
                .filter(|&v| !is_sorted_bits(v as u64, n))
                .collect();
            assert_eq!(op_unsorted, ref_unsorted, "op_unsorted mismatch on n={n}");

            let ref_failing: Vec<u32> = ref_unsorted
                .iter()
                .copied()
                .filter(|&v| !suffix_is_sorted(n, suffix, v))
                .collect();
            assert_eq!(failing_ps, ref_failing, "failing_ps mismatch on n={n}");

            // Check SWAR entry-set analysis matches scalar.
            let active: Vec<u8> = (0..n.min(8) as u8).collect();
            let analysis = CegarSelector::analyze_entry_set_swar(fast_op, &active);
            for (i, &cw) in analysis.const_wires.iter().enumerate() {
                let all0 = ref_unsorted.iter().all(|&v| ((v >> i) & 1) == 0);
                let all1 = ref_unsorted.iter().all(|&v| ((v >> i) & 1) == 1);
                let exp = if ref_unsorted.is_empty() {
                    None
                } else if all0 {
                    Some(false)
                } else if all1 {
                    Some(true)
                } else {
                    None
                };
                assert_eq!(cw, exp, "const_wires[{i}] mismatch on n={n}");
            }
            for (c, fires) in analysis.pair_fires {
                let exp = ref_unsorted.is_empty()
                    || ref_unsorted
                        .iter()
                        .any(|&v| ((v >> c.i) & 1) == 1 && ((v >> c.j) & 1) == 0);
                assert_eq!(fires, exp, "pair_fires mismatch for {c} on n={n}");
            }
        }
    }

    #[test]
    fn test_select_batch_minimal_and_dual_dedup() {
        let mut sel = CegarSelector::new();
        let excluded = HashSet::new();
        // Mix single-inversion and multi-inversion vectors on N=8.
        let cands: Vec<u32> = (1u32..255)
            .filter(|&v| !is_sorted_bits(v as u64, 8))
            .collect();
        let cfg = BatchSelectConfig {
            max_count: 16,
            prefer_minimal_inversions: true,
            skip_duals_of_selected: true,
            sample_work_cap: 256,
        };
        let batch = sel.select_batch(8, &cands, &excluded, &cfg, None, 42);
        assert_eq!(batch.len(), 16);
        let chosen_set: HashSet<u32> = batch.iter().copied().collect();
        assert_eq!(chosen_set.len(), 16);
        for &v in &batch {
            let dv = dual_vec(8, v);
            if dv != v {
                assert!(
                    !chosen_set.contains(&dv),
                    "batch should not contain both {v:#b} and its dual {dv:#b}"
                );
            }
        }
    }
}
