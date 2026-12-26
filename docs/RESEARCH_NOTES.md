# Sorting Network Research Notes (Dec 2026)

> Compiled by `scout` for the pure-Rust `/home/user/DEV/sortnet` research campaign (SAT backend: `/home/user/DEV/nodus` @ `042bb90`, read-only).
> Primary baseline dump: [`baselines/known_best.json`](../baselines/known_best.json) and [`baselines/known_best.txt`](../baselines/known_best.txt) (23 exact networks for $N \in \{9, \dots, 20\}$, extracted from Bert Dobbelaere's `sorting_networks.html` updated **2026-12-24**).

---

## 1. Scientific Landscape & Verified Baselines (Dec 2026)

All 23 Pareto-optimal networks for $N = 9 \dots 20$ in `baselines/` were validated structurally (`0 <= i < j < N`, disjoint wires per parallel layer, exact comparator & layer counts). `runner` owns the exhaustive $2^N$ bit-sliced & scalar ground-truth audits.

### 1.1 Best-Known Table ($N = 9 \dots 20$)

| $N$ | Best-Known `(Size, Depth)` | Min-Size Bounds (`OEIS A003075`*) | Min-Depth Bounds (`OEIS A067782`) | Provenance / Notes |
|---:|---|---|---|---|
| 9 | **(25, 7)** | **25** (proven) | **7** (proven) | Floyd 1964; depth `[Par89]`, size `[CCFS16]` |
| 10 | **(29, 8)**, **(31, 7)** | **29** (proven) | **7** (proven) | Waksman 1969; d7=31 optimal `[Fon18]` |
| 11 | **(35, 8)** | **35** (proven) | **8** (proven) | Depth `[BZ14]`, size `[Harder19]` |
| 12 | **(39, 9)**, **(40, 8)** | **39** (proven) | **8** (proven) | Depth `[BZ14]`, size `[Harder19]`, d8=40 `[Fon18]` |
| 13 | (45, 10), (46, 9) | 43..45* | **9** (proven) | Juillé 1995; depth `[BZ14]` |
| 14 | (51, 10), (52, 9) | 47..51* | **9** (proven) | d10 front-concentrated; d9 symmetric variant |
| 15 | (56, 10), (57, 9) | 51..56* | **9** (proven) | SorterHunter; depth `[BZ14]` |
| 16 | (60, 10), (61, 9) | 55..60* | **9** (proven) | Matches Green 1969 (60, 10); depth `[BZ14]` |
| 17 | **(71, 12)**, **(72, 11)**, **(73, 10)** | 60..71* | **10** (proven) | d12 matches `[VM13]`; d10 **updated 2026-12-19** (74 → **73**, Doğaç Eldenk) |
| 18 | **(77, 12)**, **(78, 11)** | 65..77* | 10..11 | SorterHunter (size beat `[VM13]` 78); depth `[Baddar09]` |
| 19 | **(85, 12)**, **(86, 11)** | 70..85* | 10..11 | SorterHunter (size beat `[VM13]` 86); d11 **updated 2026-12-24** (87 → **86**, Doğaç Eldenk) |
| 20 | **(91, 12)**, **(93, 11)** | 75..91* | 10..11 | SorterHunter (size beat `[VM13]` 92); d11 3-layer prefix from `[EM14]` |

**\*Important Dec 2026 Lower-Bound Note:** On **2026-11-20**, Bert Dobbelaere reverted Van Voorhis `[VVoorh72]` inductive size lower bounds for $N \ge 13$ after an error was discovered in the 1972 proof's generalized two-value/pruning argument (with formalization work flagging $N = 93$ as the first structural exception; separate computer-assisted / Lean efforts such as Tomar's Dec 2026 analysis report tighter bounds $S(13..20) \ge 45, 50, 55, 60, 66, 71, 76, 81$, though Dobbelaere's canonical table conservatively holds the reverted bounds above pending full audit). Regardless, per campaign strategy, do **not** burn compute re-attacking $S(13)=45$ or $S(16)=60$.

### 1.2 Live Update Alert vs Older Tables

Two records moved in the **week prior to this campaign** (captured in `baselines/known_best.json`):
- `N17L73D10`: **73 CEs** at depth 10 (beats 74; contributed 2026-12-19 by Doğaç Eldenk using OpenEvolve).
- `N19L86D11`: **86 CEs** at depth 11 (beats 87; contributed 2026-12-24 by Doğaç Eldenk using OpenEvolve).

### 1.3 Target Tiers

- **Tier A (highest ROI):**
  - $N=17$: beat `71` CEs (d12), `72` CEs (d11), or `73` CEs (d10)
  - $N=18$: beat `77` CEs (d12) or `78` CEs (d11)
  - $N=19$: beat `85` CEs (d12) or `86` CEs (d11)
  - $N=20$: beat `91` CEs (d12) or `93` CEs (d11)
- **Tier B (razor-thin / depth-constrained):**
  - $N=14$: `51 -> 50` CEs, or depth-9 `52 -> 51` CEs
  - $N=15$: `56 -> 55` CEs, or depth-9 `57 -> 56` CEs
  - $N=13$ d9: `46 -> 45` CEs (or LRAT-certified UNSAT on canonical prefix subproblems)
  - $N=16$ d9: `61 -> 60` CEs
- **Tier C (exploratory):**
  - $N=18$ d10 ($D(18) \in \{10, 11\}$)

### 1.4 Notable Baseline Structural Clues

- `N14L51D10` and `N14L52D9` share a Green-style 2-layer prefix: `[(0,1),(2,3),...,(12,13)]`, `[(0,2),(1,3),(4,8),(5,9),(10,12),(11,13)]`.
- `N14L51D10` is front-concentrated with only a single comparator `(6,7)` in layer 10.
- `N16L60D10` (found independently by SorterHunter) reproduces the exact last 3 layers of Green's 1969 network.
- `N17L73D10` leaves wire `0` idle in layers 1 and 2, forming a canonical 8-pair matching on `1..16` in layer 1 and a parallel `2x2` merge in layer 2 before bringing wire `0` in at layer 3 `(0,9)` and layer 4 `(0,13)`.
- `N18L77D12` starts with a maximal adjacent matching `[(0,1),(2,3),...,(16,17)]` and a symmetric layer 2.
- `N20L93D11` uses an `[EM14]`-inspired 3-layer prefix that halves the state space aggressively before layer 4.

---

## 2. CEGAR Over 0-1 Vectors (Ehlers-Müller / Codish et al.)

By the **0-1 Principle**, a comparator network sorts all permutations iff it sorts all $2^N$ binary vectors. Directly encoding all $2^N$ vectors in SAT explodes for $N \ge 12$. CEGAR replaces the universal quantifier with a growing finite subset $T \subseteq \{0,1\}^N$ (or $T \subseteq O(P)$ after a fixed prefix $P$).

### 2.1 Core CNF Encoding (Parallel-Layer Form)

For $L$ parallel layers on $N$ channels (or $m$ active channels):
- **Topology variables:**
  - $g_{\ell, i, j}$ for $0 \le i < j < N$: comparator $(i, j)$ is placed in layer $\ell$.
  - $u_{\ell, i}$: wire $i$ is **unused** in layer $\ell$.
  - Exactly-one per wire per layer:
    $$u_{\ell, i} + \sum_{j < i} g_{\ell, j, i} + \sum_{j > i} g_{\ell, i, j} = 1$$
    (Use pairwise AMO for small $N$ or Sinz sequential counter / commander AMO for $N \ge 14$; keep the EO clause explicit so unused tracking is cheap.)
- **Optional size cap:** $\sum_{\ell, i < j} g_{\ell, i, j} \le K$ via a Sinz sequential counter (or totalizer — Sinz is simple, propagates well in CDCL, and supports incremental tightening via a single assumption literal $s_{M, K}$!).
- **Data variables per test vector $x \in T$:**
  - $v^x_{\ell, i}$ for $\ell = 0 \dots L$, $0 \le i < N$.
  - Fix $v^x_{0, i} = x_i$ (unit clauses; note constants propagate immediately and shrink the formula!).
  - **Sorted output target (direct synthesis):** For a vector of Hamming weight $w = \sum_i x_i$, fix $v^x_{L, i} = 0$ for $i < N - w$ and $v^x_{L, i} = 1$ for $i \ge N - w$ (unit clauses! Zero extra output-sorting clauses!).
  - **Comparator semantics** (6 binary/ternary clauses per active pair $(i,j)$ in layer $\ell$):
    - If $g_{\ell, i, j}$: $v_{\ell+1, i} = v_{\ell, i} \land v_{\ell, j}$ and $v_{\ell+1, j} = v_{\ell, i} \lor v_{\ell, j}$.
      - $(\neg g \lor \neg v_{\ell,i} \lor v_{\ell+1,j})$, $(\neg g \lor \neg v_{\ell,j} \lor v_{\ell+1,j})$, $(\neg g \lor v_{\ell,i} \lor v_{\ell,j} \lor \neg v_{\ell+1,j})$
      - $(\neg g \lor v_{\ell,i} \lor \neg v_{\ell+1,i})$, $(\neg g \lor v_{\ell,j} \lor \neg v_{\ell+1,i})$, $(\neg g \lor \neg v_{\ell,i} \lor \neg v_{\ell,j} \lor v_{\ell+1,i})$
    - If $u_{\ell, i}$: $v_{\ell+1, i} = v_{\ell, i}$:
      - $(\neg u \lor \neg v_{\ell,i} \lor v_{\ell+1,i})$, $(\neg u \lor v_{\ell,i} \lor \neg v_{\ell+1,i})$
  - **Pro-tip (Ehlers-Müller):** In a fixed-prefix problem, **never** include vectors $x \in O(P)$ that are already sorted, or vectors whose value is already constant (`0` everywhere or `1` everywhere). They yield trivial unit clauses.
  - **Pro-tip (Suffix-equivalence in LNS):** When synthesizing middle window $M'$ in $P \circ M' \circ S$, do **not** fix $v^x_{L,i}$ to sorted; instead propagate $v^x_{L,i}$ through the *fixed* suffix comparators $S$ (no `g` guard — just unconditional `min`/`max` clauses: 3 clauses per output wire, 6 clauses per suffix CE, **constant-folding** away any wire already fixed!) and assert unit sorted targets at the output of $S$!

### 2.2 High-ROI Seed Selection (Round 0)

Start with **32–64** maximally informative vectors (not random!):
1. **Middle Hamming weights** ($w \approx \lfloor N/2 \rfloor$ and $w = \lfloor N/2 \rfloor \pm 1$) — highest entropy, eliminate ~80% of bogus candidates in Round 0.
2. **Single-inversion vectors** (e.g. `0...0101...1` adjacent inversions at every boundary `k, k+1`) — immediately force the final adjacent-comparator coverage (End-Game connectivity).
3. **Worst-case `P o S` failures** (in LNS): sample vectors from $O(P)$ that fail `P o S` (i.e. removing $M$ breaks them), stratified across Hamming weights $w = 1 \dots N-1$.
4. **Farthest-first / Hamming-diverse greedily chosen subset** from the failing set: pick vector 1 randomly, then iteratively pick the failing vector maximizing minimum Hamming distance to the current seed set.

### 2.3 Batch Counterexample Selection (Rounds $1+$)

- Adding only **1 counterexample per CEGAR round** causes thrashing (hundreds of solver calls, slowly rediscovering the same bug across shifted Hamming weights).
- Adding **all** failing vectors blows up the CNF immediately.
- **Sweet spot:** Add a **diverse batch of 16–32 failing vectors per round**, stratified by:
  1. Distinct **Hamming weight** $w$ (cover every failing weight first).
  2. Distinct **earliest inversion position** (first index $i$ with $y_i = 1, y_{i+1} = 0$ after candidate network).
  3. Maximum **Hamming distance** from previously added vectors.
  4. **In LNS:** If a vector $x$ fails `P o M' o S` and its dual/complement $\overline{x}^{rev}$ is also in $O(P)$ and fails, optionally include both for balanced constraint pressure.
- **Fallback:** When `|failing| <= 32`, add all remaining failing vectors at once.
- **Bonus optimization (CEGAR pruning):** If a candidate network fails, first check if any counterexample has a *very small* Hamming distance to an already-satisfied vector; such pairs constrain single comparators sharply.

### 2.4 Incremental vs Rebuild Tradeoffs in `nodus`

| Mode | When to Use | Why |
|---|---|---|
| **Single-thread incremental `nodus::Solver`** | Small/medium windows ($k \le 14$, $|T| \le 256$), early CEGAR rounds | Zero re-parsing/re-encoding; learned conflict clauses over topology variables `g[l][i][j]` persist across all CEGAR rounds! |
| **Fresh `nodus::PortfolioSolver` (16T)** | Hard UNSAT proofs, large LNS windows ($k \ge 16$), or when 1T incremental stalls > 10–30s | 16T portfolio diversification + `enable_sym_break` breaks hard combinatorial plateaus orders of magnitude faster. |
| **Certified UNSAT (`attach_lrat`)** | Proof targets (`N=6 d4`, `N=13 d9` prefix subproblems) | Run single-thread `nodus::Solver` with `PROOF == true` / `attach_lrat`, then verify externally via `$HOME/bin/lrat-check`. Note: to certify UNSAT of a CEGAR instance, you only need the **final finite vector set $T$** to be UNSAT — if no network sorts $T \subseteq \{0,1\}^N$, then a fortiori no network sorts all of $\{0,1\}^N$! (Huge win: $T$ is typically tiny!) |

**Rule of thumb:** Keep a round-based hybrid: run 1T incremental CEGAR with a per-round budget (e.g., 5–15s); if a single round times out on the current $T$, immediately escalate that frozen $T$ to 16T `PortfolioSolver` (with `enable_sym_break` on) for a deeper push (30–120s). If 16T proves UNSAT on $T$, **the whole problem (for that fixed prefix/window/budget) is UNSAT** — immediately stop and move to the next window!

---

## 3. Symmetry Breaking & Normal Forms

### 3.1 Standard Comparator Normal Form
- Every comparator satisfies $0 \le i < j < N$. (No reverse comparators.)
- Disjoint consecutive comparators commute; canonicalize by sorting within each ASAP layer by $(i, j)$.

### 3.2 Parberry Maximal First Layer & Canonical Prefixes `[Par89, BZ14, CCEMS16]`
- By permuting input channels, the first layer of any network can be assumed to contain disjoint pairs $(0,1), (2,3), \dots, (2\lfloor N/2 \rfloor - 2, 2\lfloor N/2 \rfloor - 1)$ (any maximal matching on $N$ wires is isomorphic up to channel permutation).
- For **minimal-depth** searches, a non-maximal first layer can always be extended with a redundant disjoint comparator (unless $N$ is odd, leaving 1 wire idle).
- **2- and 3-layer canonical prefixes** (e.g., Green 4-wire blocks `(0,2),(1,3)` in layer 2, or Parberry pairwise `[Par92]` / `[EM14]` prefixes): drastically reduce $O(P)$:
  - $N=16$: Green's 2-layer prefix reduces $2^{16} = 65{,}536$ vectors to only $\approx 1{,}296$ ($6^4$); 3-layer reduces to $15^2 = 225$!
  - $N=17..20$: An `[EM14]`-style 3-layer prefix collapses $2^{20} = 1{,}048{,}576$ vectors down to a few hundred–thousand vectors, making full-network CEGAR tractable.
- **Note for size-optimal searches:** Fixing a maximal first layer is WLOG for *depth* and almost always holds for *size*, though strictly speaking proving *size* optimality requires checking non-maximal / smaller-prefix equivalence classes (e.g. via canonical orbit enumeration). In *record hunting* (upper bounds), fixing strong maximal 1–3 layer prefixes is pure win!

### 3.3 Dual-Reversal (Reflection) Symmetry
Define the dual operator on wires & bits: $i \mapsto N - 1 - i$, $b \mapsto 1 - b$.
- A comparator $(i, j)$ maps to $(N-1-j, N-1-i)$.
- **Symmetric mode** (used heavily in SorterHunter for even $N$, e.g., `N14L52D9`): pair every non-self-dual comparator $(i, j)$ with its mirror $(N-1-j, N-1-i)$.
  - Cuts the number of independent SAT topology variables in **half**.
  - Cuts the number of distinct 0-1 test vectors nearly in **half** (only need to check one representative per complement-reversal orbit!).
  - **Caveat:** Optimal size networks for **odd** $N$ (and sometimes even $N$, e.g. `N14L51D10`, `N16L60D10`? Actually Green's 16 is symmetric!) may be asymmetric — always run **both** symmetric and unrestricted modes!

### 3.4 "The End Game" — Last Layer Normal Form (LLNF) `[CCEMS16]`
Codish, Cruz-Filipe, Ehlers, Müller & Schneider-Kamp prove that **WLOG** the last layer of any sorting network (for minimal depth, and preserving size optimality with care for redundant additions) can be restricted to:
1. **Adjacent channels only:** Every comparator in layer $L$ has the form $(i, i+1)$.
   - Eliminates $\binom{N}{2} - (N-1)$ variables per last layer! For $N=20$, that drops last-layer candidates from `190` to just `19`!
2. **Maximality / no adjacent idle wires:** Do not leave two consecutive channels $(i, i+1)$ both unused in the last layer (adding $(i, i+1)$ is always safe/valid).
   - Reduces valid last-layer configurations to the **Padovan count** $K_N = P_{N+5}$ (much smaller than Fibonacci $F_{N+1} - 1$).
   - **Careful for exact size minimization:** When constraining **size** $\le K$, do *not* force adding redundant comparators in the last layer (only enforce *adjacent-only* `(i, i+1)`!). For pure **depth** feasibility without a tight size cap, both adjacent-only and no-adjacent-idle are safe!
3. **Co-saturation / penultimate layer pruning:** In layer $L-1$, any comparator $(i, j)$ whose endpoints are connected to adjacent pairs in $L$ can be constrained against dead patterns; more practically in SAT-CEGAR, simply adding the adjacent-only constraint on layer $L$ plus prohibiting two consecutive layers from having an identical comparator $(i, i+1)$ already captures the lion's share of speedup.
4. **End-game coverage (necessary condition):** For every boundary $i \in \{0, \dots, N-2\}$, the vector $0^i 1 0 1^{N-2-i}$ requires at least one comparator crossing the cut between $\{0..i\}$ and $\{i+1..N-1\}$ — and specifically in the last layer(s), every adjacent pair $(i, i+1)$ not already resolved by $P \circ \dots \circ (L-1)$ must appear in layer $L$!

### 3.5 Non-Redundancy & Adjacent-Commutation Constraints
Inside a synthesized window $M'$ (or full network):
- **No duplicate consecutive comparators:** $\neg(g_{\ell, i, j} \land g_{\ell+1, i, j})$. (If $(i,j)$ runs in layer $\ell$, running it in $\ell+1$ is a pure no-op!)
- **No dead comparators under $O(P)$:** Before encoding $M'$, scan $O(P)$ bit-sliced: for each pair $(i, j)$, check if `∃v ∈ O(P) : v[i] == 1 && v[j] == 0`. If **false**, $(i, j)$ can never swap anything entering $M'$ — fix $g_{0, i, j} = 0$! (Even stronger: track wire-wise lower/upper bounds `[0, 1]` and `x[i] <= x[j]` implication closure over $O(P)$! A comparator $(i, j)$ is redundant in layer 0 of $M'$ iff $x_i \le x_j$ holds for all $x \in O(P)$.)
- **ASAP-push canonicalization (layer form):** If wire $i$ and wire $j$ are *both* unused in layer $\ell$, forbid placing $(i, j)$ in layer $\ell+1$:
  $$(u_{\ell, i} \land u_{\ell, j}) \implies \neg g_{\ell+1, i, j}$$
  This kills huge permutation symmetry across layers without losing ANY valid minimum-depth (or minimum-size!) network!
- **Comparator-list form symmetry breaking** (if using sequential slots $t = 0 \dots K-1$ instead of layers):
  - Forbid consecutive identical pairs: $\neg(c_{t,i,j} \land c_{t+1,i,j})$.
  - Break commutation of disjoint consecutive pairs: if $\{i,j\} \cap \{a,b\} = \emptyset$, enforce $(i,j) <_{\text{lex}} (a,b)$ whenever $c_{t,i,j} \land c_{t+1,a,b}$ (only for **size-only** synthesis, or with explicit ASAP depth tracking).
  - **Note:** For depth-constrained targets (`d10`, `d11`, `d9`), **layer form** is strictly superior to slot form because depth is free and ASAP-push handles ordering cleanly. For reducing `k -> k-1` comparators inside a small localized window, **slot form** with $K = k-1$ gives exact control over comparator count and allows depth to rearrange freely (just re-check ASAP depth afterward if targeting a depth-constrained record!).

---

## 4. SAT-LNS Window Re-Synthesis

Exact full-network SAT synthesis stalls past $N \approx 13$. **SAT-LNS (Destroy-and-Repair)** breaks the barrier by locking a valid prefix $P$ and suffix $S$ from a known valid network $P \circ M \circ S$, removing $M$ (size $k$), and asking `nodus` to synthesize $M'$ of size $k - 1$ (or same size $k$ with lower depth!).

### 4.1 Exact Suffix-Equivalence Feasibility (The #1 Speedup)

A naive window optimizer requires $M'(x) = M(x)$ (exact functional equivalence of $M'$ to $M$). That is **vastly over-constrained**!

**True feasibility condition:**
$$\forall x \in O(P): \quad S(M'(x)) \text{ is sorted}$$

Even if $M'(x) \neq M(x)$ on half of all inputs, as long as $S$ still cleans up the residual inversions, $P \circ M' \circ S$ is a valid sorting network!
- **How to encode cleanly:**
  1. Compute the exact surviving output set $O(P)$ from prefix $P$ (store as compact bitset / `Vec<u32>` for $N \le 20$; even $2^{20}$ bits is only **128 KiB** — fits completely in L2 cache!).
  2. For each test vector $x \in T \subseteq O(P)$:
     - Fix $M'$ input wires to $x$.
     - Encode $M'$ (unknown topology $g$, size $\le k-1$).
     - **Chain the fixed suffix $S$ unconditionally** right onto $M'$'s output wires (each CE $(a, b) \in S$ creates 2 fresh wires $a' = a \land b$, $b' = a \lor b$, 6 tiny clauses — and simplify/propagate constants if any wire is already fixed to `0` or `1` across $M'$).
     - Assert unit clauses at the final output of $S$: $y_i = 0$ for $i < N - w(x)$, $y_i = 1$ for $i \ge N - w(x)$.
  3. **Even better — drop dead suffix wires:** If a comparator in $S$ only touches wires that never intersect $M'$'s active wire set (and aren't transitively affected), skip encoding it! (Or more precisely: compute the **backward cone of influence** / forward affected wires starting from the wires touched by $M$.)
  4. **Verify $P \circ M' \circ S$ exhaustively** against **ALL** $2^N$ inputs using `core`'s SWAR bit-sliced verifier (in microseconds for $N=14$, <1 ms for $N=20$!). Any failing input $x^*$ gives its prefix output $P(x^*) \in O(P)$ as the exact CEGAR counterexample to inject!
     - **Subtle bug trap:** Always inject **$P(x^*)$** (the vector *entering* $M'$), **NOT** $x^*$ (the raw input entering $P$)!

### 4.2 Window Geometries (Use All Three!)

| Geometry | Definition | Typical Size $k$ | Best For |
|---|---|---:|---|
| **(a) Contiguous Comparator Slice** | Drop $k$ consecutive comparators in topological order `[start..start+k]` | $k \in [6, 16]$ | Fine-grained `-1 CE` shaving anywhere in the network (especially middle/late transition). |
| **(b) Contiguous Parallel Layer Slice** | Drop 2–4 consecutive ASAP layers `L[a..a+w]` (all CEs in those layers) | $k \in [10, 26]$, $w \in \{2, 3, 4\}$ | **Joint size + depth reduction!** Can also test compressing `3 layers -> 2 layers` at same/smaller size! |
| **(c) Localized Active-Wire Subset** | Pick a cluster of $m \le 12$ wires (e.g., high-activity wires or contiguous band `[lo..lo+m]`) within a layer range `[a..b]`; freeze all other wires' comparators | $k \in [6, 16]$, $m \in [6, 12]$ | **Late-stage / deep networks ($N=17..20$)!** Far fewer possible pairs $\binom{m}{2}$ (at $m=8$: 28 pairs vs 190 pairs at $N=20$!), so `nodus` solves much larger $k$ quickly! |

**Important geometric nuance for (c):** When freezing comparators outside the active wire subset `W` inside `[a..b]`, be careful with **ordering**! Either:
- Only include comparators in `M` that are completely *inside* `W` and can be rescheduled strictly between the same frozen boundary layers (sound: treat frozen comparators in `[a..b]` touching `W` as layer splits, OR only select intervals `[a..b]` where no comparator crosses between `W` and `V \ W` — OR include the crossing comparators inside `S_mid` as fixed unconditional gates chained between sub-layers!).
- That "chained fixed crossing gates between layers" trick is **100% exact** and unlocks huge windows on $N=17..20$!

### 4.3 Breaking Local Minima in SAT-LNS
Published record networks (especially SorterHunter outputs) are already deep local minima under 1-CE deletion and small swaps:
1. **Diversify first (don't only hammer the single published file!):** Generate a pool of 20–200 *distinct* valid networks at record size (via `evolver` with uphill/neutral mutations), deduplicated by canonical output-set / structural hash, then sweep SAT-LNS across the pool!
2. **Neutral re-synthesis (`k -> k` randomized):** If `k -> k-1` is UNSAT for all windows of a network, run SAT-LNS with **same size $k$** and a **blocking clause** forbidding the current window's exact comparator set. This jumps cleanly to structurally distinct valid networks at the exact same record size, which often unlock a `-1 CE` reduction in an *overlapping* adjacent window!
3. **2-pass overlapping windows:** Slide windows with stride $k/2$ (50% overlap). On a `-1 CE` hit, immediately restart the sweep from the new record network (and also run `prune_redundant`!).
4. **Prioritize high-density & low-reduction-ratio windows:** Windows near layers `3..7` (where $O(P)$ has shrunk enough that CEGAR converges fast, yet before the rigid adjacent-only End Game) usually have the highest hit rate for `-1 CE` breakthroughs on $N=17..20$.

### 4.4 Positive-Control Validation Strategy
Before burning hours on record hunting, verify the SAT-LNS pipeline on **non-trivial** positive controls:
- Take valid `N14L51D10` (51 CEs) and `N17L71D12` (71 CEs).
- Inject a **non-trivial** extra comparator inside a middle layer (e.g., perturb a window of 8–10 CEs into a valid 9–11 CE window that contains **no** duplicate consecutive comparator and **no** trivial no-op — e.g. by running a few random neutral/uphill mutations inside that window!).
- Confirm `lns_sat` reduces `52 -> 51` ($N=14$) and `72 -> 71` ($N=17$) via genuine suffix-aware CEGAR synthesis, verified exhaustively on all $2^N$ inputs!

---

## 5. Diversification & Local Search (SorterHunter-Style)

Distilled directly from Bert Dobbelaere's `SorterHunter` (`github.com/bertdobbelaere/SorterHunter`), adapted to pure Rust multi-threaded execution:

### 5.1 The 6 Core Mutations + Escape Moves
1. **Remove CE** (downhill step: delete random comparator from mutable region).
2. **Swap two CEs** at random positions in the list.
3. **Replace CE** at a random position with a random distinct comparator `(a, b)`.
4. **Cross I/O lines** of two CEs `(a, b)` and `(c, d)` → `(a, d)` and `(c, b)` (re-ordered to `i < j`, skipping degenerate `a == d` or `c == b`).
5. **Swap adjacent intersecting CEs** (share exactly one wire — swapping disjoint CEs is a no-op and must be skipped!).
6. **Rewire half-pair** (change 1 endpoint of a random CE to a different wire, re-ordering to `i < j`).
7. **Uphill escape (`force_valid_uphill_step`):** Periodically (e.g., every `EscapeRate` rejected steps) insert a duplicate CE before the final layer (guaranteed valid!) or a random CE, allowing escape from record local minima.
8. **Prefix-swap / prefix perturbation:** Swap or slightly perturb the fixed prefix across parallel threads so threads explore different $O(P)$ manifolds (a known weakness of original SorterHunter, which kept one static prefix per run!).
9. **Dual-symmetric mode:** Mirror every mutation `(i, j) <-> (N-1-j, N-1-i)` on even $N$ (with optional toggle to asymmetric mode to catch odd/asymmetric optima like `N14L51D10`!).

### 5.2 Critical Throughput Optimization: Adaptive Test-Vector Bubbling
In `SorterHunter.cpp`:
- Store the surviving test vectors $O(P)$ packed into 64-bit SWAR words (`u64` per wire, 64 vectors evaluated per `AND`/`OR` pair!).
- Order vectors **pseudorandomly initially**, then whenever a candidate network fails on word `g` (bit position `b`), **bubble the failing vector toward word `0` / bit `0`!**
- **Impact:** Over 99.9% of random mutants fail within the **very first 64-bit word** (single pass of ~50–90 `AND`/`OR` pairs = **~30 nanoseconds** per mutant!). Only rare valid mutants pay the full pass over $O(P)$.
- **Caveat for SA / soft-fitness mode:** Only use early-abort bubbling in **strict validity-accepting** mode (SorterHunter). In **simulated annealing** over invalid networks (minimizing unsorted count / Hamming inversion error), evaluate either the full $O(P)$ or a fixed stratified sample (e.g. 512–4096 vectors) plus exact verification when error reaches 0.

### 5.3 Orthogonal Convex Hull Tracking & Pool Deduplication
- Track the full Pareto frontier of non-dominated `(size, depth)` pairs (not just single min-size!).
- Maintain a **diverse valid-network pool** per `(N, target_size)` (e.g. top 64–256 distinct networks) deduplicated by a canonical fingerprint (e.g. hash of ASAP-sorted layer comparators and/or dual-canonicalized representation). Feed these directly into `lns_sat`!

---

## 6. Operational Playbook for `encoder` & `runner`

### 6.1 Concrete Parameter Defaults
- **CEGAR seeds:** `32` (for $N \le 14$), `48–64` (for $N \in [17, 20]$).
- **CEGAR counterexample batch:** `16–32` diverse failing vectors per round (fallback: all failing vectors if $\le 32$).
- **LNS window sizes:**
  - Comparator slice: start at `k = 8, 10, 12` (fast sweeps), escalate to `k = 14, 16` on promising layers `3..8`.
  - Layer slice: `2` layers (fast), `3` layers (high-value structural shifts), `4` layers (heavy push via wire-subset restriction).
  - Wire-subset slice: `m = 8, 10, 12` active wires.
- **Timeouts:**
  - Round 1T incremental budget: `5–10s` per CEGAR round before escalating to 16T `PortfolioSolver` (`30–120s`).
  - Whole-window cap: `30s` (fast sweep), `120–300s` (deep push on Tier A).
- **LRAT proofs (`nodus`):**
  - Use 1T `nodus::Solver` with `attach_lrat` (runtime hook for const-generic `PROOF == true`), verify every UNSAT proof externally with `$HOME/bin/lrat-check` (expect `c VERIFIED` and exit 0).

### 6.2 Adaptive Campaign Loop (Stages 2–3)
1. **Quick baseline sweep:** Run fast `k = 8, 10` comparator-slice + 2-layer LNS directly on `baselines/known_best.json` targets (Tier A first: `N17..N20`, both min-size and d11). Measure SAT / UNSAT / timeout rates and avg CEGAR rounds per `(N, geometry)`.
2. **Diversify ↔ LNS alternation:** If a record network yields mostly UNSAT/timeouts on LNS, run `evolver` (parallel threads, uphill + neutral mutations) to generate a diverse pool of valid networks at record size (and probe directly for `-1 CE` luck!), then re-sweep LNS across the new pool + neutral `k -> k` jumps.
3. **Zero-trust verification:** Every single improvement MUST pass BOTH `verify_exhaustive_swar` AND `verify_exhaustive_scalar` on all $2^N$ inputs, plus `prune_redundant` check, exact ASAP depth check, and standard form `0 <= i < j < N`.

---

## 7. References

- **`[Baddar09]`** S. W. Al-Haj Baddar. *Finding Better Sorting Networks*. PhD dissertation, Kent State University, 2009.
- **`[BZ14]`** D. Bundala, J. Závodný. *Optimal Sorting Networks*. LATA 2014, LNCS 8370, Springer, 2014.
- **`[CCEMS16]`** M. Codish, L. Cruz-Filipe, T. Ehlers, M. Müller, P. Schneider-Kamp. *Sorting Networks: To the End and Back Again* (conf. title: *The End Game*). JCSS, 2016.
- **`[CCFS16]`** M. Codish, L. Cruz-Filipe, M. Frank, P. Schneider-Kamp. *Sorting Nine Inputs Requires Twenty-Five Comparisons*. JCSS 82(3), May 2016.
- **`[Ehlers17]`** T. Ehlers. *Merging Almost Sorted Sequences Yields a 24-Sorter*. IPL 118(C), Feb 2017.
- **`[EM14]`** T. Ehlers, M. Müller. *Faster Sorting Networks for 17, 19 and 20 Inputs*. 2014.
- **`[Fon18]`** J. A. R. Fonollosa. *Joint Size and Depth Optimization of Sorting Networks*. 2018.
- **`[Harder19]`** J. Harder. *sortnetopt*. `https://github.com/jix/sortnetopt`, Dec 2019.
- **`[Par89]`** I. Parberry. *A Computer Assisted Optimal Depth Lower Bound for Sorting Networks with Nine Inputs*. 1989.
- **`[Par92]`** I. Parberry. *The Pairwise Sorting Network*. Parallel Processing Letters, 1992.
- **`[TAOCPv3]`** D. E. Knuth. *The Art of Computer Programming, Vol. 3: Sorting and Searching*, 2nd ed., 1998.
- **`[VM13]`** V. K. Valsalam, R. Miikkulainen. *Using Symmetry and Evolutionary Search to Minimize Sorting Networks*. JMLR 14:303–331, 2013.
- **`[VVoorh72]`** D. C. Van Voorhis. *Toward a Lower Bound for Sorting Networks*. IBM Symposium, 1972 (note: inductive lower-bound error flagged Nov 2026).
- **`[Wang25]`** C. Wang. *Depth-13 Sorting Networks for 28 Channels*. 2025.
- **SorterHunter & Tables:** B. Dobbelaere, `https://github.com/bertdobbelaere/SorterHunter` and `https://bertdobbelaere.github.io/sorting_networks.html` (updated 2026-12-24; includes 2026-12-19 `N17L73D10` and 2026-12-24 `N19L86D11` contributions from Doğaç Eldenk).

---

## 8. Self-Duality Audit & Tier B/C Prefix Recipes (Wave 3)

### 8.1 Exact Self-Duality Audit Across All 23 Baselines
Audited every layer of every network in `baselines/known_best.json` under dual wire-reversal `i -> N - 1 - i` (`(i, j) <-> (N-1-j, N-1-i)`):

- **Even $N$ (12 / 12 = 100% strictly layer-by-layer self-dual!):**
  - `N10L29D8`, `N10L31D7` (`full_SD=true`, all layers `S`)
  - `N12L39D9`, `N12L40D8` (`full_SD=true`)
  - `N14L51D10`, `N14L52D9` (`full_SD=true`)
  - `N16L60D10`, `N16L61D9` (`full_SD=true`)
  - `N18L77D12`, `N18L78D11` (`full_SD=true`)
  - `N20L91D12`, `N20L93D11` (`full_SD=true`)
- **Odd $N$ (0 / 11 self-dual):**
  - None are globally layer-by-layer self-dual (center wires break exact pairing). Notable near-structured case: `N17L73D10` leaves wire `0` idle in `L0..L1` (8-pair matching on `1..16`), and `N13L45D10`/`N17L71D12`/`N19L85D12` contain 1–4 center gates (`i+j == N-1`).

**Actionable implication:**
- For **all even-$N$ Tier A/B/C targets** (`N14`, `N16 d9`, `N18`, `N20`), `self_dual = true` matches 100% of current records and cuts SAT variables & Sinz cardinality weight roughly in half — run `self_dual = true` **first** to reach 4–6 layer windows, then also check `self_dual = false` to avoid missing asymmetric optima (note `N14L52D9` previously had an asymmetric predecessor).
- For **even-to-even projection**, projecting a *dual pair* (`wire 0 = 0` AND `wire N-1 = 1`) preserves self-duality (e.g., `N20 -> N18`, `N18 -> N16`, `N16 -> N14`).

### 8.2 Tier B/C Prefix Families & Literature Recipes
- **Dec 2026 OpenEvolve updates (`N17L73D10`, `N19L86D11`):** Both were contributed by Doğaç Eldenk (fal.ai) using OpenEvolve (LLM-guided evolutionary search). No published proof paper or fixed prefix constraint is attached beyond Dobbelaere's live table; both are asymmetric odd-$N$ networks.
- **Tier C `D(18) = 10` (`N=18`, 10 layers; smallest open $D(N)$, known $10 \le D(18) \le 11$):**
  - **`[Wang25]` (`arXiv:2511.04107`, Depth-13 for 28 channels)** provides the highest-leverage template: **reflectional symmetry (`self_dual = true`)** + **split-prefix composition** (`16+12 -> 28`) + greedy comparator-by-comparator prefix extension + SAT completion of remaining layers.
  - Direct `N=18 d10` analogues to try with `cegar_sat`:
    1. **Mirrored `8+8+2` / `N20 [EM14]`-style prefix:** take `N20L93D11`'s first 3 layers (`L0..L2`, built from paired blocks `0..7` vs `12..19` with middle `8..11`) and remove one dual pair from the middle (or project `wire 9 = 0, wire 10 = 1`) to yield a tight self-dual 3-layer prefix for 18 channels.
    2. **Mirrored `9+9` split:** two parallel 9-channel depth-7 sorting-network prefixes (3 layers) merged on `0..8` and `9..17`, or `Green-16` 3-layer prefix on `{0..7, 10..17}` with `(8,9)` paired in L0 and cross-linked into L1..L2.
    3. **Self-dual greedy 3-layer extension:** start from maximal adjacent L0 `[(0,1),...,(16,17)]`, greedily add dual pairs minimizing `|O(P)|` through L2 (like `[Wang25]` / SorterHunter greedy A), then run `cegar_sat` (`self_dual = true`, End-Game LLNF on L9) for the remaining 7 layers!
- **Tier B (`N14` 50 CEs / d9 51 CEs, `N16 d9` 60 CEs, `N13 d9` 45 CEs):**
  - `N14L51D10` and `N14L52D9` share the identical self-dual Green-style 2-layer prefix `L0: [(0,1),...,(12,13)], L1: [(0,2),(1,3),(4,8),(5,9),(10,12),(11,13)]`; testing alternative self-dual 2–3 layer prefixes (plus `N16 -> N14` dual-pair projections) directly escapes the shared basin.
  - `N16L61D9` is self-dual (`L0..L2` is a 4-block 8-pair matching each layer) — prime target for `self_dual = true` 4–5 layer LNS and `cegar_sat` with End-Game adjacent-only last layer.
  - `N13L46D9` is asymmetric (`L0` leaves wire `6` idle, `L1` leaves wires `1, 11` idle); `N14 -> N13` wire projections give fresh asymmetric prefixes for `N13 d9` (`46 -> 45` or LRAT UNSAT on canonical prefix subproblems).

