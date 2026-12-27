//! Canonical sorting network representation, structural transforms,
//! exact prefix output-set `O(P)` extraction, and minimal JSON/text codecs.

use std::collections::{BTreeSet, HashMap};
use std::fmt;

/// Maximum channel count supported by fixed-size SWAR wire arrays.
pub const MAX_SWAR_N: usize = 32;

/// Maximum channel count supported by dense `OutputBitset` (2^22 bits = 512 KiB).
pub const MAX_BITSET_N: usize = 22;

/// Bit patterns for the lowest 6 wires representing all 64 6-bit integers `0..64`
/// where lane `b` (bit position `b`) holds bit `w` of integer `b`.
pub const SWAR_BASIS: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

/// A single comparator in standard form `i < j`.
///
/// Semantics on a 0-1 vector: wire `i` receives `min(x[i], x[j])` and
/// wire `j` receives `max(x[i], x[j])`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Comparator {
    pub i: u8,
    pub j: u8,
}

impl Comparator {
    /// Creates a comparator in standard form `(min(a, b), max(a, b))`.
    ///
    /// # Panics
    /// Panics if `a == b`.
    #[inline]
    pub fn new(a: u8, b: u8) -> Self {
        assert!(a != b, "comparator endpoints must be distinct (got {a})");
        if a < b {
            Self { i: a, j: b }
        } else {
            Self { i: b, j: a }
        }
    }

    /// Attempts to create a valid standard-form comparator on `n` channels.
    #[inline]
    pub fn try_new(a: usize, b: usize, n: usize) -> Option<Self> {
        if a == b || a >= n || b >= n || n > u8::MAX as usize + 1 {
            return None;
        }
        let (i, j) = if a < b { (a as u8, b as u8) } else { (b as u8, a as u8) };
        Some(Self { i, j })
    }

    /// Returns `true` iff `self.i < self.j` and `(self.j as usize) < n`.
    #[inline]
    pub fn is_valid(self, n: usize) -> bool {
        self.i < self.j && (self.j as usize) < n
    }

    /// Returns `true` iff the two comparators touch disjoint wires.
    #[inline]
    pub fn disjoint(self, other: Self) -> bool {
        self.i != other.i && self.i != other.j && self.j != other.i && self.j != other.j
    }

    /// Returns the dual comparator under wire reversal `k -> n - 1 - k` and bit negation.
    #[inline]
    pub fn reverse_wires(self, n: usize) -> Self {
        let hi = (n - 1) as u8;
        Self {
            i: hi - self.j,
            j: hi - self.i,
        }
    }

    /// Maps both endpoints through a channel permutation and restores standard form.
    #[inline]
    pub fn permute(self, perm: &[u8]) -> Self {
        Self::new(perm[self.i as usize], perm[self.j as usize])
    }

    /// Applies this comparator to a scalar bit-packed 0-1 vector (branchless).
    ///
    /// Bit `k` represents channel `k`. A swap occurs iff bit `i` is 1 and bit `j` is 0.
    #[inline]
    pub fn apply_scalar(self, x: u64) -> u64 {
        let bi = (x >> self.i) & 1;
        let bj = (x >> self.j) & 1;
        let swap = bi & !bj;
        x ^ (swap << self.i) ^ (swap << self.j)
    }

    /// Applies this comparator to a `u32` bit-packed 0-1 vector (branchless).
    #[inline]
    pub fn apply_u32(self, x: u32) -> u32 {
        let bi = (x >> self.i) & 1;
        let bj = (x >> self.j) & 1;
        let swap = bi & !bj;
        x ^ (swap << self.i) ^ (swap << self.j)
    }

    /// Applies this comparator across 64 parallel bit-sliced vectors.
    #[inline]
    pub fn apply_swar(self, wires: &mut [u64]) {
        let i = self.i as usize;
        let j = self.j as usize;
        let a = wires[i];
        let b = wires[j];
        wires[i] = a & b;
        wires[j] = a | b;
    }

    /// Returns `(self.i as usize, self.j as usize)`.
    #[inline]
    pub fn as_pair(self) -> (usize, usize) {
        (self.i as usize, self.j as usize)
    }
}

impl fmt::Display for Comparator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({},{})", self.i, self.j)
    }
}

/// Returns `true` iff the lowest `n` bits of `x` are non-decreasing (`0*1*`).
#[inline]
pub fn is_sorted_bits(x: u64, n: usize) -> bool {
    if n <= 1 {
        return true;
    }
    debug_assert!(n <= 63);
    let mask = (1u64 << n) - 1;
    let inv = !x & mask;
    (inv & inv.wrapping_add(1)) == 0
}

/// Applies a slice of comparators to a scalar 0-1 vector `x`.
#[inline]
pub fn apply_comparators_u32(comparators: &[Comparator], mut x: u32) -> u32 {
    for &c in comparators {
        x = c.apply_u32(x);
    }
    x
}

/// Returns `true` iff `suffix(v)` is sorted for 0-1 vector `v`.
#[inline]
pub fn suffix_is_sorted(n: usize, suffix: &[Comparator], v: u32) -> bool {
    let out = apply_comparators_u32(suffix, v);
    is_sorted_bits(out as u64, n)
}

/// Filters `candidates` to those for which `suffix(v)` is NOT sorted.
pub fn suffix_unsorted_inputs(n: usize, suffix: &[Comparator], candidates: &[u32]) -> Vec<u32> {
    candidates
        .iter()
        .copied()
        .filter(|&v| !suffix_is_sorted(n, suffix, v))
        .collect()
}

/// Computes exact greedy ASAP parallel depth for a comparator slice on `n` channels.
///
/// Uses a zero-allocation stack array for `n <= MAX_SWAR_N`.
#[inline]
pub fn compute_depth(n: usize, comparators: &[Comparator]) -> usize {
    if comparators.is_empty() {
        return 0;
    }
    if n <= MAX_SWAR_N {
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
        return max_depth as usize;
    }
    let mut wire_ready = vec![0usize; n];
    let mut max_depth = 0usize;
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
    max_depth
}

/// Decomposes a comparator slice into exact greedy ASAP parallel layers.
pub fn compute_layers(n: usize, comparators: &[Comparator]) -> Vec<Vec<Comparator>> {
    let mut wire_ready = vec![0usize; n];
    let mut layers: Vec<Vec<Comparator>> = Vec::new();
    for &c in comparators {
        let i = c.i as usize;
        let j = c.j as usize;
        let d = wire_ready[i].max(wire_ready[j]);
        if d == layers.len() {
            layers.push(Vec::new());
        }
        layers[d].push(c);
        let next = d + 1;
        wire_ready[i] = next;
        wire_ready[j] = next;
    }
    layers
}

/// Compact bitset holding subsets of `{0, ..., 2^n - 1}` (128 KiB for `n = 20`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputBitset {
    pub n: usize,
    pub bits: Vec<u64>,
}

impl OutputBitset {
    /// Creates an empty bitset for `n`-bit 0-1 vectors (`n <= MAX_BITSET_N`).
    pub fn new(n: usize) -> Self {
        assert!(n <= MAX_BITSET_N, "OutputBitset supports n <= {MAX_BITSET_N}, got {n}");
        let total = 1usize << n;
        Self {
            n,
            bits: vec![0u64; total.div_ceil(64)],
        }
    }

    /// Clears all bits in this bitset in place without deallocating.
    #[inline]
    pub fn clear(&mut self) {
        self.bits.fill(0);
    }

    #[inline]
    pub fn insert(&mut self, v: u32) {
        let idx = v as usize;
        self.bits[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn contains(&self, v: u32) -> bool {
        let idx = v as usize;
        ((self.bits[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    /// Number of distinct vectors in this set.
    pub fn len(&self) -> usize {
        self.bits.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.bits.iter().all(|&w| w == 0)
    }

    /// Materializes the set as a strictly ascending `Vec<u32>`.
    pub fn to_vec(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.len());
        for (word_idx, &word) in self.bits.iter().enumerate() {
            let mut w = word;
            let base = (word_idx as u32) << 6;
            while w != 0 {
                let bit = w.trailing_zeros();
                out.push(base | bit);
                w &= w - 1;
            }
        }
        out
    }

    /// Computes a deterministic 64-bit FNV-1a fingerprint over the bitset words.
    pub fn fingerprint(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ (self.n as u64);
        for &w in &self.bits {
            h ^= w;
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        h
    }

    /// Returns the number of unsorted vectors contained in this set.
    pub fn unsorted_count(&self) -> usize {
        let mut count = 0usize;
        for (word_idx, &word) in self.bits.iter().enumerate() {
            let mut w = word;
            let base = (word_idx as u32) << 6;
            while w != 0 {
                let bit = w.trailing_zeros();
                if !is_sorted_bits((base | bit) as u64, self.n) {
                    count += 1;
                }
                w &= w - 1;
            }
        }
        count
    }

    /// Returns the sorted set of Hamming weights represented in this set.
    pub fn count_by_weight(&self) -> Vec<usize> {
        let mut counts = vec![0usize; self.n + 1];
        for (word_idx, &word) in self.bits.iter().enumerate() {
            let mut w = word;
            let base = (word_idx as u32) << 6;
            while w != 0 {
                let bit = w.trailing_zeros();
                counts[(base | bit).count_ones() as usize] += 1;
                w &= w - 1;
            }
        }
        counts
    }
}

/// Computes the exact surviving output bitset `O(P)` after applying `prefix` to all `2^n` inputs.
pub fn output_bitset_of_comparators(n: usize, prefix: &[Comparator]) -> OutputBitset {
    assert!(n <= MAX_BITSET_N, "output_bitset supports n <= {MAX_BITSET_N}, got {n}");
    assert!(n <= MAX_SWAR_N);
    let mut bitset = OutputBitset::new(n);
    if n == 0 {
        bitset.insert(0);
        return bitset;
    }

    let chunks = if n >= 6 { 1u64 << (n - 6) } else { 1u64 };
    let lanes = if n >= 6 { 64usize } else { 1usize << n };
    let mut wires = [0u64; MAX_SWAR_N];
    let mut out = [0u32; 64];

    for c in 0..chunks {
        let basis_n = n.min(6);
        for w in 0..basis_n {
            wires[w] = SWAR_BASIS[w];
        }
        for w in 6..n {
            wires[w] = 0u64.wrapping_sub((c >> (w - 6)) & 1);
        }
        for &comp in prefix {
            comp.apply_swar(&mut wires);
        }
        out.fill(0);
        for (w, &wire_bits) in wires[..n].iter().enumerate() {
            let mut b = wire_bits;
            if lanes < 64 {
                b &= (1u64 << lanes) - 1;
            }
            let mask = 1u32 << w;
            while b != 0 {
                let lane = b.trailing_zeros() as usize;
                out[lane] |= mask;
                b &= b - 1;
            }
        }
        for &v in &out[..lanes] {
            bitset.insert(v);
        }
    }
    bitset
}

/// Computes the exact sorted, deduplicated output set `O(P)` after applying `prefix`.
pub fn output_set_of_comparators(n: usize, prefix: &[Comparator]) -> Vec<u32> {
    output_bitset_of_comparators(n, prefix).to_vec()
}

/// Computes the set of vectors in `O(P)` that are still NOT sorted by `suffix`.
///
/// That is, vectors `v in O(P)` such that `suffix(v)` is unsorted.
pub fn failing_after_prefix_and_suffix(
    n: usize,
    prefix: &[Comparator],
    suffix: &[Comparator],
) -> Vec<u32> {
    let op = output_bitset_of_comparators(n, prefix);
    let mut out = Vec::new();
    for (word_idx, &word) in op.bits.iter().enumerate() {
        let mut w = word;
        let base = (word_idx as u32) << 6;
        while w != 0 {
            let bit = w.trailing_zeros();
            let v = base | bit;
            if !suffix_is_sorted(n, suffix, v) {
                out.push(v);
            }
            w &= w - 1;
        }
    }
    out
}

/// Returns `true` iff `perm` is the identity permutation `0..perm.len()`.
#[inline]
pub fn is_identity_perm(perm: &[u8]) -> bool {
    perm.iter().enumerate().all(|(i, &p)| p as usize == i)
}

/// Applies wire permutation `perm` to a bit-packed 0-1 vector (`bit a -> bit perm[a]`).
#[inline]
pub fn apply_perm_u32(perm: &[u8], x: u32) -> u32 {
    let mut out = 0u32;
    let mut bits = x;
    while bits != 0 {
        let a = bits.trailing_zeros() as usize;
        out |= 1u32 << perm[a];
        bits &= bits - 1;
    }
    out
}

/// Result of pushing a boundary wire permutation `π` rightward through a fixed suffix `S`
/// via Knuth TAOCP 5.3.4 Ex. 16 untangling: `S(π(x)) == π'(S_π(x))` for all `x ∈ {0,1}^n`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuffixOrbitVariant {
    /// Entry boundary permutation `π` (wire `a` maps to `entry_perm[a]`).
    pub entry_perm: Vec<u8>,
    /// Canonicalized standard-form transformed suffix `S_π` (`|S_π| == |S|`, `depth(S_π) == depth(S)`).
    pub suffix: Vec<Comparator>,
    /// Residual exit permutation `π'` (`0..n` when `π' == id`).
    pub exit_perm: Vec<u8>,
    /// ASAP parallel depth of `S_π`.
    pub depth: usize,
    /// Canonical structural fingerprint of `S_π` (invariant to intra-layer commutation).
    pub canonical_fp: u64,
}

/// Pushes boundary wire permutation `entry_perm` rightward through standard-form suffix `suffix`
/// using Knuth TAOCP 5.3.4 Ex. 16 untangling.
///
/// Lemma: for every standard comparator `(i, j)` (`i < j`), let `a = π⁻¹(i)`, `b = π⁻¹(j)`.
/// - If `a < b`: emit `(a, b)`, leaving `π` unchanged.
/// - If `a > b`: emit `(b, a)`, updating `π ← π ∘ (a b)` (equivalently swapping `inv[i], inv[j]`).
///
/// Returns `(s_pi, exit_perm)` satisfying:
/// - `suffix(entry_perm(x)) == exit_perm(s_pi(x))` for all `x ∈ {0,1}^n`,
/// - `s_pi.len() == suffix.len()`,
/// - `compute_depth(n, &s_pi) == compute_depth(n, suffix)`.
pub fn push_perm_through_suffix(
    n: usize,
    entry_perm: &[u8],
    suffix: &[Comparator],
) -> (Vec<Comparator>, Vec<u8>) {
    assert_eq!(entry_perm.len(), n, "entry_perm length must equal n");
    let mut perm = entry_perm.to_vec();
    let mut inv = vec![0usize; n];
    for (a, &p) in perm.iter().enumerate() {
        let pi = p as usize;
        assert!(pi < n, "entry_perm value {pi} out of bounds for n={n}");
        inv[pi] = a;
    }

    let mut out = Vec::with_capacity(suffix.len());
    for &c in suffix {
        let i = c.i as usize;
        let j = c.j as usize;
        let a = inv[i];
        let b = inv[j];
        if a < b {
            out.push(Comparator::new(a as u8, b as u8));
        } else {
            out.push(Comparator::new(b as u8, a as u8));
            perm.swap(a, b);
            inv.swap(i, j);
        }
    }
    (out, perm)
}

/// Canonicalizes a comparator slice into ASAP parallel layers with sorted comparators per layer,
/// returning `(canonical_slice, depth, fingerprint)`.
pub fn canonicalize_suffix_slice(n: usize, suffix: &[Comparator]) -> (Vec<Comparator>, usize, u64) {
    let mut layers = compute_layers(n, suffix);
    let depth = layers.len();
    let mut flat = Vec::with_capacity(suffix.len());
    for layer in &mut layers {
        layer.sort();
        flat.extend_from_slice(layer);
    }
    let mut h = fingerprint_comparators(n, &flat);
    for layer in &layers {
        h ^= (layer.len() as u64) << 32;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    (flat, depth, h)
}

/// Enumerates distinct, non-identity `π' == id` suffix variants `{S_π}` obtained by pushing
/// single 2-wire transpositions `π = (a b)` rightward through `suffix` via Knuth TAOCP 5.3.4 Ex. 16.
///
/// Guarantees:
/// - Every returned variant satisfies `is_identity_perm(&v.exit_perm)`.
/// - Every returned variant satisfies `v.depth <= compute_depth(n, suffix)` (0 depth increase).
/// - Excludes the original canonical suffix `S` and deduplicates by canonical suffix fingerprint.
/// - Deterministic `(a, b)` enumeration order, capped at `max_variants`.
pub fn enumerate_suffix_orbit(
    n: usize,
    suffix: &[Comparator],
    max_variants: usize,
) -> Vec<SuffixOrbitVariant> {
    if n < 2 || suffix.is_empty() || max_variants == 0 {
        return Vec::new();
    }

    let (_, orig_depth, orig_fp) = canonicalize_suffix_slice(n, suffix);
    let mut touched = vec![false; n];
    for &c in suffix {
        touched[c.i as usize] = true;
        touched[c.j as usize] = true;
    }
    let active: Vec<usize> = (0..n).filter(|&w| touched[w]).collect();
    if active.len() < 2 {
        return Vec::new();
    }

    let mut seen: BTreeSet<u64> = BTreeSet::new();
    seen.insert(orig_fp);
    let mut out = Vec::with_capacity(max_variants.min(32));
    let mut entry_perm: Vec<u8> = (0..n as u8).collect();

    for ai in 0..active.len() {
        let a = active[ai];
        for bi in (ai + 1)..active.len() {
            let b = active[bi];
            entry_perm.swap(a, b);
            let (raw_s_pi, exit_perm) = push_perm_through_suffix(n, &entry_perm, suffix);
            if is_identity_perm(&exit_perm) {
                let (canon_s_pi, depth, fp) = canonicalize_suffix_slice(n, &raw_s_pi);
                if depth <= orig_depth && seen.insert(fp) {
                    out.push(SuffixOrbitVariant {
                        entry_perm: entry_perm.clone(),
                        suffix: canon_s_pi,
                        exit_perm,
                        depth,
                        canonical_fp: fp,
                    });
                    if out.len() >= max_variants {
                        entry_perm.swap(a, b);
                        return out;
                    }
                }
            }
            entry_perm.swap(a, b);
        }
    }
    out
}

/// Computes a 64-bit structural fingerprint of a comparator list.
pub fn fingerprint_comparators(n: usize, comparators: &[Comparator]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ (n as u64);
    h = h.wrapping_mul(0x0100_0000_01b3);
    for &c in comparators {
        let code = ((c.i as u64) << 8) | (c.j as u64);
        h ^= code;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Canonical sorting network with optional metadata.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Network {
    pub n: usize,
    pub comparators: Vec<Comparator>,
    pub name: Option<String>,
    pub source: Option<String>,
}

impl Network {
    /// Creates a network from standard-form comparators.
    pub fn new(n: usize, comparators: Vec<Comparator>) -> Self {
        Self {
            n,
            comparators,
            name: None,
            source: None,
        }
    }

    /// Creates a network with optional name and source metadata.
    pub fn with_meta(
        n: usize,
        comparators: Vec<Comparator>,
        name: Option<String>,
        source: Option<String>,
    ) -> Self {
        Self {
            n,
            comparators,
            name,
            source,
        }
    }

    /// Constructs a network from raw `(a, b)` pairs, normalizing each to `i < j`.
    pub fn from_pairs(n: usize, pairs: &[(usize, usize)]) -> Self {
        let mut comparators = Vec::with_capacity(pairs.len());
        for &(a, b) in pairs {
            let c = Comparator::try_new(a, b, n)
                .unwrap_or_else(|| panic!("invalid comparator ({a}, {b}) for n={n}"));
            comparators.push(c);
        }
        Self::new(n, comparators)
    }

    /// Flattens parallel layers into a comparator sequence.
    pub fn from_layers(n: usize, layers: &[Vec<Comparator>]) -> Self {
        let mut comparators = Vec::new();
        for layer in layers {
            for &c in layer {
                assert!(c.is_valid(n), "invalid comparator {c} for n={n}");
                comparators.push(c);
            }
        }
        Self::new(n, comparators)
    }

    /// Returns all comparators as `(i, j)` pairs.
    pub fn as_pairs(&self) -> Vec<(usize, usize)> {
        self.comparators.iter().map(|c| c.as_pair()).collect()
    }

    /// Number of comparators (CEs).
    #[inline]
    pub fn size(&self) -> usize {
        self.comparators.len()
    }

    /// Exact greedy ASAP parallel depth.
    pub fn depth(&self) -> usize {
        compute_depth(self.n, &self.comparators)
    }

    /// Exact greedy ASAP layer decomposition.
    pub fn layers(&self) -> Vec<Vec<Comparator>> {
        compute_layers(self.n, &self.comparators)
    }

    /// Validates channel bounds and standard form `0 <= i < j < n`.
    pub fn validate_structure(&self) -> Result<(), String> {
        if self.n > 63 {
            return Err(format!("n={} exceeds maximum supported value 63", self.n));
        }
        for (idx, &c) in self.comparators.iter().enumerate() {
            if !c.is_valid(self.n) {
                return Err(format!(
                    "comparator #{idx} = ({}, {}) is invalid for n={}",
                    c.i, c.j, self.n
                ));
            }
        }
        Ok(())
    }

    /// Evaluates the network on a single 0-1 vector `x`.
    #[inline]
    pub fn apply_scalar(&self, x: u32) -> u32 {
        apply_comparators_u32(&self.comparators, x)
    }

    /// Evaluates slice `comparators[start..end]` on a single 0-1 vector `x`.
    #[inline]
    pub fn apply_range_scalar(&self, start: usize, end: usize, x: u32) -> u32 {
        apply_comparators_u32(&self.comparators[start..end], x)
    }

    /// Evaluates the network on 64 parallel bit-sliced vectors.
    #[inline]
    pub fn apply_swar(&self, wires: &mut [u64]) {
        for &c in &self.comparators {
            c.apply_swar(wires);
        }
    }

    /// Returns the dual network obtained by reversing all wires `k -> n - 1 - k`.
    pub fn dual(&self) -> Self {
        let comparators = self
            .comparators
            .iter()
            .map(|c| c.reverse_wires(self.n))
            .collect();
        Self {
            n: self.n,
            comparators,
            name: self.name.clone(),
            source: self.source.clone(),
        }
    }

    /// Applies a wire permutation (must be a bijection on `0..n`) and restores standard form.
    ///
    /// Note: permuting wires preserves sorting validity iff the permutation preserves the
    /// first layer structure (or when applied to a full network for symmetry inspection —
    /// strictly, arbitrary wire permutation preserves *existence* of a sorting network only
    /// up to min/max flipping, whereas wire reversal `dual()` always preserves sorting!).
    pub fn permute_wires(&self, perm: &[u8]) -> Self {
        assert_eq!(perm.len(), self.n, "permutation length mismatch");
        let comparators = self.comparators.iter().map(|c| c.permute(perm)).collect();
        Self {
            n: self.n,
            comparators,
            name: self.name.clone(),
            source: self.source.clone(),
        }
    }

    /// Canonicalizes the network into ASAP layers with comparators sorted within each layer.
    ///
    /// This preserves the exact function on every input vector because disjoint comparators
    /// commute.
    pub fn canonicalize_layers(&self) -> Self {
        let mut layers = self.layers();
        for layer in &mut layers {
            layer.sort();
        }
        let mut out = Self::from_layers(self.n, &layers);
        out.name = self.name.clone();
        out.source = self.source.clone();
        out
    }

    /// Computes a canonical structural fingerprint invariant to intra-layer commutation.
    pub fn canonical_fingerprint(&self) -> u64 {
        let canon = self.canonicalize_layers();
        let mut h = fingerprint_comparators(canon.n, &canon.comparators);
        let layers = canon.layers();
        for layer in layers {
            h ^= (layer.len() as u64) << 32;
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        h
    }

    /// Returns the lexicographically smaller of `self.canonicalize_layers()` and
    /// `self.dual().canonicalize_layers()`.
    pub fn canonical_form_with_dual(&self) -> Self {
        let a = self.canonicalize_layers();
        let b = self.dual().canonicalize_layers();
        if a.comparators <= b.comparators { a } else { b }
    }

    /// Computes a duality-invariant canonical fingerprint.
    pub fn dual_canonical_fingerprint(&self) -> u64 {
        let c = self.canonical_form_with_dual();
        c.canonical_fingerprint()
    }

    /// Removes strictly dead comparators (those that NEVER swap on any of the `2^n` inputs).
    ///
    /// Returns `(pruned_network, removed_indices)`.
    pub fn prune_dead(&self) -> (Self, Vec<usize>) {
        if self.comparators.is_empty() || self.n <= 1 {
            return (self.clone(), Vec::new());
        }
        assert!(self.n <= MAX_SWAR_N);
        let mut ever_swapped = vec![false; self.comparators.len()];
        let chunks = if self.n >= 6 { 1u64 << (self.n - 6) } else { 1u64 };
        let valid_mask = if self.n >= 6 { !0u64 } else { (1u64 << (1usize << self.n)) - 1 };
        let mut wires = [0u64; MAX_SWAR_N];

        for c in 0..chunks {
            let basis_n = self.n.min(6);
            for w in 0..basis_n {
                wires[w] = SWAR_BASIS[w];
            }
            for w in 6..self.n {
                wires[w] = 0u64.wrapping_sub((c >> (w - 6)) & 1);
            }
            for (k, &comp) in self.comparators.iter().enumerate() {
                let i = comp.i as usize;
                let j = comp.j as usize;
                let a = wires[i];
                let b = wires[j];
                if !ever_swapped[k] && ((a & !b) & valid_mask) != 0 {
                    ever_swapped[k] = true;
                }
                wires[i] = a & b;
                wires[j] = a | b;
            }
        }

        let mut kept = Vec::with_capacity(self.comparators.len());
        let mut removed = Vec::new();
        for (k, &comp) in self.comparators.iter().enumerate() {
            if ever_swapped[k] {
                kept.push(comp);
            } else {
                removed.push(k);
            }
        }
        (
            Self::with_meta(self.n, kept, self.name.clone(), self.source.clone()),
            removed,
        )
    }

    /// Eliminates dead and functionally redundant comparators from a valid sorting network.
    ///
    /// First strips strictly dead comparators in a single SWAR pass, then greedily deletes
    /// any remaining comparator whose removal still yields a valid sorting network over all
    /// `2^n` inputs. Returns `(pruned_network, total_removed_count)`.
    pub fn prune_redundant(&self) -> (Self, usize) {
        let (mut cur, dead) = self.prune_dead();
        let mut total_removed = dead.len();
        if !crate::verifier::verify_slice_fast(cur.n, &cur.comparators) {
            return (cur, total_removed);
        }

        // Reuse a single scratch buffer across the greedy backward pass.
        let mut candidate = Vec::with_capacity(cur.comparators.len());
        let mut idx = cur.comparators.len();
        while idx > 0 {
            idx -= 1;
            candidate.clear();
            candidate.extend_from_slice(&cur.comparators[..idx]);
            candidate.extend_from_slice(&cur.comparators[idx + 1..]);
            if crate::verifier::verify_slice_fast(cur.n, &candidate) {
                std::mem::swap(&mut cur.comparators, &mut candidate);
                total_removed += 1;
                let (pruned, more_dead) = cur.prune_dead();
                if !more_dead.is_empty() {
                    total_removed += more_dead.len();
                    cur = pruned;
                    idx = idx.min(cur.comparators.len());
                }
            }
        }
        (cur, total_removed)
    }

    /// Returns the exact output bitset `O(P)` after `prefix_len` comparators.
    pub fn output_bitset_after_prefix(&self, prefix_len: usize) -> OutputBitset {
        let end = prefix_len.min(self.comparators.len());
        output_bitset_of_comparators(self.n, &self.comparators[..end])
    }

    /// Returns the exact sorted, deduplicated output set `O(P)` after `prefix_len` comparators.
    pub fn output_set_after_prefix(&self, prefix_len: usize) -> Vec<u32> {
        self.output_bitset_after_prefix(prefix_len).to_vec()
    }

    /// Returns a 64-bit fingerprint of the prefix output set `O(P)`.
    pub fn output_set_fingerprint(&self, prefix_len: usize) -> u64 {
        self.output_bitset_after_prefix(prefix_len).fingerprint()
    }

    /// Returns the indices of the first `k` comparators that are in the first parallel layer.
    pub fn first_layer_size(&self) -> usize {
        self.layers().first().map_or(0, Vec::len)
    }

    /// Returns a compact diversity signature combining canonical structure and layer profile.
    pub fn diversity_key(&self) -> u64 {
        self.dual_canonical_fingerprint()
    }

    /// Returns `true` iff this network is self-dual (invariant under wire reversal `k -> n-1-k`
    /// after canonicalizing ASAP layers).
    pub fn is_self_dual(&self) -> bool {
        let a = self.canonicalize_layers();
        let b = self.dual().canonicalize_layers();
        a.comparators == b.comparators
    }

    /// Counts how many consecutive leading ASAP layers are self-dual.
    pub fn self_dual_prefix_layers(&self) -> usize {
        let layers = self.layers();
        let mut count = 0usize;
        for layer in &layers {
            let mut orig = layer.clone();
            orig.sort();
            let mut dual: Vec<Comparator> = layer.iter().map(|c| c.reverse_wires(self.n)).collect();
            dual.sort();
            if orig == dual {
                count += 1;
            } else {
                break;
            }
        }
        count
    }

    /// Counts how many consecutive trailing ASAP layers are self-dual.
    pub fn self_dual_suffix_layers(&self) -> usize {
        let layers = self.layers();
        let mut count = 0usize;
        for layer in layers.iter().rev() {
            let mut orig = layer.clone();
            orig.sort();
            let mut dual: Vec<Comparator> = layer.iter().map(|c| c.reverse_wires(self.n)).collect();
            dual.sort();
            if orig == dual {
                count += 1;
            } else {
                break;
            }
        }
        count
    }

    /// Knuth / Van-Voorhis constant-propagation wire-pruning projection.
    ///
    /// Fixes input channel `wire` to constant `1` (`fixed_one == true`) or `0` (`fixed_one == false`),
    /// propagates the constant through every comparator (deleting every gate it touches and tracking
    /// channel identity so standard form `0 <= i < j < n - 1` is maintained), and returns the
    /// resulting `(n - 1)`-channel network.
    ///
    /// For any valid `n`-wire sorting network, all `2 * n` projections yield valid `(n - 1)`-wire
    /// sorting networks (typically with fresh topologies and prefixes distinct from known baselines).
    pub fn project_wire(&self, wire: usize, fixed_one: bool) -> Self {
        assert!(self.n >= 2, "project_wire requires n >= 2, got {}", self.n);
        assert!(wire < self.n, "wire {wire} out of range for n={}", self.n);

        let m = self.n - 1;
        let mut const_pos = wire;
        // `map[phys]` gives the logical channel ID in `0..m` for `phys != const_pos`.
        let mut map = vec![usize::MAX; self.n];
        let mut next_id = 0usize;
        for w in 0..self.n {
            if w != wire {
                map[w] = next_id;
                next_id += 1;
            }
        }

        let mut out = Vec::with_capacity(self.comparators.len());
        for &c in &self.comparators {
            let i = c.i as usize;
            let j = c.j as usize;
            if i == const_pos {
                if fixed_one {
                    // min(1, x_j) = x_j -> wire i; max(1, x_j) = 1 -> wire j.
                    map[i] = map[j];
                    map[j] = usize::MAX;
                    const_pos = j;
                }
                // If fixed_one == false: min(0, x_j) = 0 stays on i; no-op, delete gate.
                continue;
            }
            if j == const_pos {
                if !fixed_one {
                    // min(x_i, 0) = 0 -> wire i; max(x_i, 0) = x_i -> wire j.
                    map[j] = map[i];
                    map[i] = usize::MAX;
                    const_pos = i;
                }
                // If fixed_one == true: max(x_i, 1) = 1 stays on j; no-op, delete gate.
                continue;
            }

            let u = map[i];
            let v = map[j];
            if u < v {
                out.push(Comparator::new(u as u8, v as u8));
            } else {
                // Reversed orientation: emit standard form (v, u) and swap downstream identity.
                out.push(Comparator::new(v as u8, u as u8));
                map.swap(i, j);
            }
        }

        let name = self.name.as_ref().map(|nm| {
            format!("{nm}_proj_w{wire}_c{}", if fixed_one { 1 } else { 0 })
        });
        Self::with_meta(m, out, name, self.source.clone())
    }

    /// Returns the sorted set of wires touched by `comparators[start..end]`.
    pub fn active_wires(&self, start: usize, end: usize) -> Vec<u8> {
        let mut s = BTreeSet::new();
        for &c in &self.comparators[start..end] {
            s.insert(c.i);
            s.insert(c.j);
        }
        s.into_iter().collect()
    }

    /// Serializes this network to canonical JSON.
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(128 + self.comparators.len() * 8);
        out.push_str("{\n");
        out.push_str(&format!("  \"n\": {},\n", self.n));
        out.push_str(&format!("  \"size\": {},\n", self.size()));
        out.push_str(&format!("  \"depth\": {},\n", self.depth()));
        if let Some(ref name) = self.name {
            out.push_str(&format!("  \"name\": {},\n", json_escape(name)));
        }
        if let Some(ref source) = self.source {
            out.push_str(&format!("  \"source\": {},\n", json_escape(source)));
        }
        out.push_str("  \"comparators\": [");
        for (idx, c) in self.comparators.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("[{}, {}]", c.i, c.j));
        }
        out.push_str("]\n}\n");
        out
    }

    /// Parses a network from JSON.
    ///
    /// Expects an object with `"n"` (integer) and `"comparators"` (array of `[i, j]` pairs),
    /// plus optional `"name"`, `"id"`, `"source"`, `"size"`, `"depth"`.
    pub fn from_json(input: &str) -> Result<Self, String> {
        let val = parse_json(input)?;
        Self::from_json_value(&val)
    }

    /// Parses a network from an already-parsed [`JsonValue`].
    pub fn from_json_value(val: &JsonValue) -> Result<Self, String> {
        let obj = val
            .as_object()
            .ok_or_else(|| "expected JSON object for network".to_string())?;
        let n = obj
            .get("n")
            .and_then(JsonValue::as_usize)
            .ok_or_else(|| "missing or invalid integer field 'n'".to_string())?;
        if n > 63 {
            return Err(format!("invalid n={n} (max 63)"));
        }

        let name = obj
            .get("name")
            .or_else(|| obj.get("id"))
            .and_then(JsonValue::as_str)
            .map(str::to_string);
        let source = obj
            .get("source")
            .and_then(JsonValue::as_str)
            .map(str::to_string);

        let mut comparators = Vec::new();
        if let Some(arr) = obj.get("comparators").and_then(JsonValue::as_array) {
            for (idx, item) in arr.iter().enumerate() {
                let pair = item
                    .as_array()
                    .ok_or_else(|| format!("comparator #{idx} must be a 2-element array"))?;
                if pair.len() != 2 {
                    return Err(format!("comparator #{idx} must have length 2"));
                }
                let a = pair[0]
                    .as_usize()
                    .ok_or_else(|| format!("comparator #{idx}[0] must be integer"))?;
                let b = pair[1]
                    .as_usize()
                    .ok_or_else(|| format!("comparator #{idx}[1] must be integer"))?;
                let comp = Comparator::try_new(a, b, n)
                    .ok_or_else(|| format!("invalid comparator ({a}, {b}) for n={n}"))?;
                comparators.push(comp);
            }
        } else if let Some(layers) = obj.get("layers").and_then(JsonValue::as_array) {
            for (li, layer_val) in layers.iter().enumerate() {
                let layer = layer_val
                    .as_array()
                    .ok_or_else(|| format!("layer #{li} must be an array"))?;
                for (ci, item) in layer.iter().enumerate() {
                    let pair = item
                        .as_array()
                        .ok_or_else(|| format!("layer #{li} comp #{ci} must be [i, j]"))?;
                    if pair.len() != 2 {
                        return Err(format!("layer #{li} comp #{ci} must have length 2"));
                    }
                    let a = pair[0]
                        .as_usize()
                        .ok_or_else(|| format!("layer #{li} comp #{ci}[0] must be integer"))?;
                    let b = pair[1]
                        .as_usize()
                        .ok_or_else(|| format!("layer #{li} comp #{ci}[1] must be integer"))?;
                    let comp = Comparator::try_new(a, b, n)
                        .ok_or_else(|| format!("invalid comparator ({a}, {b}) for n={n}"))?;
                    comparators.push(comp);
                }
            }
        } else {
            return Err("missing 'comparators' (or 'layers') field".to_string());
        }

        Ok(Self::with_meta(n, comparators, name, source))
    }

    /// Serializes this network to a clean plain-text format.
    pub fn to_text(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("# n={} size={} depth={}\n", self.n, self.size(), self.depth()));
        if let Some(ref name) = self.name {
            out.push_str(&format!("# name: {name}\n"));
        }
        if let Some(ref source) = self.source {
            out.push_str(&format!("# source: {source}\n"));
        }
        out.push_str(&format!("{} {} {}\n", self.n, self.size(), self.depth()));
        for c in &self.comparators {
            out.push_str(&format!("{} {}\n", c.i, c.j));
        }
        out
    }

    /// Parses a network from plain text.
    ///
    /// Supports both:
    /// - Header line `n size depth` followed by `i j` lines, and
    /// - Optional `#` comment lines and `(i,j)` / `[i,j]` / `i:j` tokens (e.g. Dobbelaere format).
    pub fn from_text(input: &str) -> Result<Self, String> {
        let mut n: Option<usize> = None;
        let mut name: Option<String> = None;
        let mut source: Option<String> = None;
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        let mut header_seen = false;

        for (line_no, raw) in input.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            if let Some(rest) = line.strip_prefix('#') {
                let rest = rest.trim();
                if let Some(val) = rest.strip_prefix("name:") {
                    name = Some(val.trim().to_string());
                } else if let Some(val) = rest.strip_prefix("source:") {
                    source = Some(val.trim().to_string());
                } else if let Some(val) = rest.strip_prefix("n=") {
                    if let Some(tok) = val.split_whitespace().next()
                        && let Ok(parsed) = tok.parse::<usize>()
                    {
                        n = Some(parsed);
                    }
                }
                continue;
            }

            if !header_seen
                && !line.contains('(')
                && !line.contains('[')
                && !line.contains(',')
                && !line.contains(':')
            {
                let nums: Vec<usize> = line
                    .split_whitespace()
                    .filter_map(|t| t.parse::<usize>().ok())
                    .collect();
                if nums.len() == 3 {
                    n = Some(nums[0]);
                    header_seen = true;
                    continue;
                }
                if nums.len() == 1 && n.is_none() {
                    n = Some(nums[0]);
                    header_seen = true;
                    continue;
                }
            }

            // Parse pairs separated by whitespace, commas, parentheses, brackets, or colons.
            let cleaned: String = line
                .chars()
                .map(|ch| if ch.is_ascii_digit() { ch } else { ' ' })
                .collect();
            let nums: Vec<usize> = cleaned
                .split_whitespace()
                .map(|t| {
                    t.parse::<usize>()
                        .map_err(|e| format!("line {}: invalid integer '{t}': {e}", line_no + 1))
                })
                .collect::<Result<_, _>>()?;
            if nums.len() % 2 != 0 {
                return Err(format!(
                    "line {}: expected even number of integers, got {}",
                    line_no + 1,
                    nums.len()
                ));
            }
            for chunk in nums.chunks_exact(2) {
                pairs.push((chunk[0], chunk[1]));
            }
        }

        let n = n.unwrap_or_else(|| {
            pairs
                .iter()
                .flat_map(|&(a, b)| [a, b])
                .max()
                .map_or(0, |m| m + 1)
        });
        let mut comparators = Vec::with_capacity(pairs.len());
        for (idx, &(a, b)) in pairs.iter().enumerate() {
            let comp = Comparator::try_new(a, b, n)
                .ok_or_else(|| format!("comparator #{idx} = ({a}, {b}) invalid for n={n}"))?;
            comparators.push(comp);
        }
        Ok(Self::with_meta(n, comparators, name, source))
    }
}

impl fmt::Display for Network {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Network(n={}, size={}, depth={}", self.n, self.size(), self.depth())?;
        if let Some(ref name) = self.name {
            write!(f, ", name={name}")?;
        }
        write!(f, ")")
    }
}

// ---------------------------------------------------------------------------
// Minimal zero-dependency JSON parser / escaper
// ---------------------------------------------------------------------------

/// Minimal JSON value representation used for zero-dependency network/baseline I/O.
#[derive(Clone, Debug, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Number(f64),
    Integer(i64),
    String(String),
    Array(Vec<JsonValue>),
    Object(HashMap<String, JsonValue>),
}

impl JsonValue {
    pub fn as_object(&self) -> Option<&HashMap<String, JsonValue>> {
        match self {
            Self::Object(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Integer(v) => Some(*v),
            _ => None,
        }
    }

    pub fn as_usize(&self) -> Option<usize> {
        match self {
            Self::Integer(v) if *v >= 0 => usize::try_from(*v).ok(),
            _ => None,
        }
    }
}

/// Escapes a Rust string as a valid JSON string literal.
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Parses a JSON document into a [`JsonValue`].
pub fn parse_json(input: &str) -> Result<JsonValue, String> {
    let mut p = JsonParser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let v = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes at offset {}", p.pos));
    }
    Ok(v)
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| format!("unexpected EOF at offset {}", self.pos))?;
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => Ok(JsonValue::String(self.parse_string()?)),
            b't' => self.expect_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.expect_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.expect_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(format!("unexpected byte '{}' at offset {}", other as char, self.pos)),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at offset {}", self.pos))
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, String> {
        self.pos += 1; // '{'
        let mut map = HashMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at offset {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }

    fn parse_array(&mut self) -> Result<JsonValue, String> {
        self.pos += 1; // '['
        let mut arr = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(arr));
        }
        loop {
            arr.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(arr));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected '\"' at offset {}", self.pos));
        }
        self.pos += 1;
        let mut buf = Vec::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => {
                    return String::from_utf8(buf)
                        .map_err(|e| format!("invalid UTF-8 in JSON string: {e}"));
                }
                b'\\' => {
                    if self.pos >= self.bytes.len() {
                        return Err("unterminated escape sequence".to_string());
                    }
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => buf.push(b'"'),
                        b'\\' => buf.push(b'\\'),
                        b'/' => buf.push(b'/'),
                        b'b' => buf.push(0x08),
                        b'f' => buf.push(0x0c),
                        b'n' => buf.push(b'\n'),
                        b'r' => buf.push(b'\r'),
                        b't' => buf.push(b'\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let ch = char::from_u32(code).ok_or_else(|| {
                                format!("unsupported unicode escape \\u{code:04x}")
                            })?;
                            let mut tmp = [0u8; 4];
                            buf.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
                        }
                        other => return Err(format!("invalid escape '\\{}'", other as char)),
                    }
                }
                other => buf.push(other),
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_hex4(&mut self) -> Result<u32, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated \\u escape".to_string());
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid hex in \\u escape".to_string())?;
        self.pos += 4;
        u32::from_str_radix(s, 16).map_err(|_| format!("invalid hex '{s}' in \\u escape"))
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let mut is_float = false;
        while let Some(b) = self.peek() {
            match b {
                b'0'..=b'9' => self.pos += 1,
                b'.' | b'e' | b'E' | b'+' | b'-' => {
                    is_float = true;
                    self.pos += 1;
                }
                _ => break,
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid number bytes".to_string())?;
        if !is_float {
            if let Ok(v) = s.parse::<i64>() {
                return Ok(JsonValue::Integer(v));
            }
        }
        let f = s
            .parse::<f64>()
            .map_err(|e| format!("invalid number '{s}': {e}"))?;
        Ok(JsonValue::Number(f))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_is_sorted_bits() {
        assert!(is_sorted_bits(0b0000, 4));
        assert!(is_sorted_bits(0b1000, 4));
        assert!(is_sorted_bits(0b1100, 4));
        assert!(is_sorted_bits(0b1110, 4));
        assert!(is_sorted_bits(0b1111, 4));
        assert!(!is_sorted_bits(0b0100, 4));
        assert!(!is_sorted_bits(0b0001, 4));
        assert!(!is_sorted_bits(0b1010, 4));
        assert!(!is_sorted_bits(0b0111, 4));
    }

    #[test]
    fn test_dual_and_json_roundtrip() {
        let net = Network::from_pairs(
            4,
            &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)],
        );
        assert_eq!(net.size(), 5);
        assert_eq!(net.depth(), 3);
        let json = net.to_json();
        let parsed = Network::from_json(&json).unwrap();
        assert_eq!(parsed.n, net.n);
        assert_eq!(parsed.comparators, net.comparators);
        let text = net.to_text();
        let parsed_txt = Network::from_text(&text).unwrap();
        assert_eq!(parsed_txt.comparators, net.comparators);

        let dual = net.dual();
        assert_eq!(dual.size(), 5);
        assert_eq!(dual.depth(), 3);
        assert_eq!(dual.dual().comparators, net.comparators);
    }

    #[test]
    fn test_output_set_exact() {
        // After a disjoint first layer on N=4: (0,1), (2,3).
        // Each pair maps {00,01,10,11} -> {00,10,11} (3 states), so 3 * 3 = 9 outputs.
        let net = Network::from_pairs(4, &[(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]);
        let op = net.output_set_after_prefix(2);
        assert_eq!(op.len(), 9);
        assert!(op.windows(2).all(|w| w[0] < w[1]));
        // After full sorting network on N=4: exactly N+1 = 5 sorted outputs.
        let full = net.output_set_after_prefix(5);
        assert_eq!(full, vec![0b0000, 0b1000, 0b1100, 0b1110, 0b1111]);
    }

    #[test]
    fn test_self_dual_helpers() {
        let net4 = Network::from_pairs(4, &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]);
        assert!(net4.is_self_dual());
        assert_eq!(net4.self_dual_prefix_layers(), 3);
        assert_eq!(net4.self_dual_suffix_layers(), 3);

        // Asymmetric perturbation in last layer only breaks full self-duality, keeps prefix layers.
        let asym = Network::from_pairs(4, &[(0, 2), (1, 3), (0, 1), (2, 3), (0, 1)]);
        assert!(!asym.is_self_dual());
        assert!(asym.self_dual_prefix_layers() >= 2);
        assert_eq!(asym.self_dual_suffix_layers(), 0);
    }

    #[test]
    fn test_project_wire_all_projections_valid() {
        for n in [4usize, 5, 6, 8, 9, 10] {
            let net = crate::baselines::builtin_network(n).expect("builtin exists");
            for wire in 0..n {
                for fixed_one in [false, true] {
                    let proj = net.project_wire(wire, fixed_one);
                    assert_eq!(proj.n, n - 1);
                    assert!(
                        crate::verifier::verify_slice_fast(proj.n, &proj.comparators),
                        "SWAR failed on n={n} project_wire(wire={wire}, fixed_one={fixed_one})"
                    );
                    if n <= 8 {
                        assert_eq!(
                            crate::verifier::verify_exhaustive_scalar(proj.n, &proj.as_pairs()),
                            Ok(()),
                            "scalar failed on n={n} project_wire(wire={wire}, fixed_one={fixed_one})"
                        );
                    }
                }
            }
        }
    }
}
