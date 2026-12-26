# Sorting Network Research Campaign — Results & Audit Report

**Repository:** `/home/user/DEV/sortnet` (pure Rust, edition `2024`, zero external deps; powered by read-only `../nodus` @ `042bb90`)  
**Date:** 2026-12-26  
**Hardware:** AMD Ryzen 9 7950X3D (16C / 32T, Zen 4, up to 5.76 GHz), 91 GiB RAM, `rustc 1.99.1` / `cargo 1.99.1`  
**External Proof Checker:** `$HOME/bin/lrat-check` (x86-64 ELF, smoke-tested exit `0`, `c VERIFIED`)

---

## Executive Summary

- **Zero unverified claims:** Every baseline network (**23/23** from Bert Dobbelaere's live Dec 24, 2026 table) passed **both** the exhaustive bit-sliced `2^N` SWAR verifier and the standalone dead-simple scalar `2^N` oracle (`0 <= i < j < N`, exact size, exact greedy ASAP depth).
- **Build & test quality:** `cargo test --release` passes with **0 warnings**, **18/18** unit tests (0.50s), and **6/6** `sat_calibration` integration tests (0.64s).
- **New global sorting-network records found:** **0** (all 13 attacked Tier A / Tier B targets held firm against exhaustive `L >= 2..6` window re-synthesis, valid-network walks, Knuth/Van-Voorhis projections, and early-layer ruin-and-recreate).
- **Formal LRAT-certified UNSAT theorems produced:** **14/14** Tier B prefix-constrained subproblem theorems (+ **N=6 d4** calibration = **15/15 total**) emitted by `nodus` (`PROOF == true`) and independently verified `c VERIFIED` by **`$HOME/bin/lrat-check`** (stored in `results/lrat_proofs/`, 67 MB).
- **Total SAT-LNS window attempts logged:** **995** (`658` UNSAT proven, `15` neutral jumps, `322` timeouts, `0` record improvements), alongside **>20M** valid-network `sorter_hunter_walk` moves and **>800M** `early_layer_ruin_recreate` SA moves.
- **Live telemetry & A2 runtime:** Pure-Rust Visualis v1 producer + native Agent Angel (`angeld`) runtime (`src/telemetry.rs`), validated `EXIT 0` (`0` errors) by `visualis validate --check-layout`, streaming live with `rejected=0 stale=0` across `sortnet-wave3a-tier-a`, `sortnet-wave3b-tier-a`, and `sortnet-stage3-tier-bc`.

> **Important Dec 2026 literature updates** caught during baseline acquisition (`baselines/known_best.json`, updated 2026-12-24):
> - `N17L73D10` (`73` CEs, depth `10`, not `74`; Doğaç Eldenk, 2026-12-19)
> - `N19L86D11` (`86` CEs, depth `11`, not `87`; Doğaç Eldenk, 2026-12-24)
> - `[VVoorh72]` size lower bounds for `N >= 13` were reverted by Dobbelaere on 2026-11-20.
> - **12/12 (100%)** of even-`N` baselines (`N=10, 12, 14, 16, 18, 20`) are strictly layer-by-layer **self-dual** (`i -> N-1-i`); **0/11** odd-`N` baselines are self-dual.

---

## Stage 1: Calibration, Baseline Audit & Throughput Benchmarks

### 1.1 Exhaustive `2^N` SWAR vs Scalar Throughput (`campaign bench`)

| Baseline | N | Size | Depth | `2^N` Inputs | SWAR 1T (ms) | SWAR 1T (Mvec/s) | SWAR 16T (ms) | Scalar 1T (ms) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `N14L51D10` | 14 | 51 | 10 | 16,384 | 0.0091 | 1,798.8 | 0.2270 | 1.02 |
| `N16L60D10` | 16 | 60 | 10 | 65,536 | 0.0416 | 1,573.6 | 0.2299 | 4.79 |
| `N17L71D12` | 17 | 71 | 12 | 131,072 | 0.0978 | 1,340.6 | 0.2294 | 11.25 |
| `N18L77D12` | 18 | 77 | 12 | 262,144 | 0.2172 | 1,207.1 | 0.2336 | 24.10 |
| `N19L85D12` | 19 | 85 | 12 | 524,288 | 0.4573 | 1,146.5 | 0.3140 | 52.70 |
| `N20L91D12` | 20 | 91 | 12 | 1,048,576 | 0.9452 | 1,109.4 | 0.4796 | 108.85 |

Single-threaded bit-sliced SWAR achieves **~112–115×** speedup over the minimal scalar oracle, verifying all 1,048,576 inputs of `N=20` in **0.95 ms** (0.48 ms on 16T).

### 1.2 Baseline Audit (`sortnet audit-baselines --dir baselines --scalar`)

**23/23 PASS** on both exhaustive `2^N` SWAR and standalone scalar oracles, matching exact claimed comparator counts and ASAP parallel depths (`N=9..20`, `N9L25D7` through `N20L93D11`).

### 1.3 Mandatory SAT Calibration Gate (`tests/sat_calibration.rs`)

| Test | Outcome | Rounds | Tests | Vars | Clauses | Time |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `calibrate_n6_depth5_sat` | SAT (`size=13, d=5`) | 1 | 20 | 491 | 5,415 | 0.9 ms |
| `calibrate_n6_depth4_unsat_lrat_certified` | UNSAT (`lrat_verified=true`) | 1 | 20 | 320 | 3,255 | 0.2 ms |
| `calibrate_n9_size25_cegar` | SAT (`size=25, d=7`) | 4 | 60 | 4,111 | 51,750 | 644.6 ms |
| `calibrate_lns_positive_control_n17_72_to_71` | Improved `72 -> 71` (non-trivial `win=[36..43]`) | 1 | 48 | 6,208 | 120,982 | 74.8 ms |
| `calibrate_lns_positive_control_n14_52_to_51` | Improved `52 -> 51` (non-trivial `win=[24..31]`) | 1 | 32 | 3,770 | 68,645 | 241.9 ms |
| `calibrate_wire_subset_crossing_gates_sound` | Sound (no trivial 0-conflict UNSAT) | — | 64 | — | — | 7.0 ms |

---

## Key Algorithmic Discoveries & Bug Fixes

1. **`O(m³) -> O(m)` Passthrough Clauses (`src/lns_sat.rs`):** Replaced per-gate passthrough loops with topology-level `wire_unused[t][local]` indicators. On `N17L71D12`, `comp 17..27 (k=10, act=15)` dropped from `2.76M` clauses / 9s `TIMEOUT` to **`494k` clauses / 1.30s `UNSAT` (1T)**.
2. **`Layer` Encoding vs `Slot` Encoding (100×–1000× Speedup):** `ASAP-push` + parallel layer variables crush sequential `Slot` encoding on mid/late windows (`N17L71D12 comp 35..45`: `3,698 ms -> 45.8 ms`; `N20L91D12 layer L8..10 k=16`: **4.5 ms UNSAT** on 1T vs 10s `TIMEOUT` for `comp 22..32 k=10`).
3. **Active-Wire `!u` Sinz Counter (`4.75×` General, `19×` Self-Dual) + Self-Dual Symmetry:** Replacing gate-sum Sinz (`L * C(m,2) * k`) with exact active-wire `!u` Sinz (`sum(!u) == 2k`, or `sum(!u_orbit) == k` in self-dual mode) plus aliasing mirrored pairs `(i,j) ↔ (N-1-j, N-1-i)` turned `N20L93D11 L6..8+1L (k=16)` from **18.1s `TIMEOUT` (16T)** into **492.3 ms `UNSAT` (1T)**, and unlocked **4-layer self-dual UNSAT proofs** on `N20L93D11 L5..9 (k=32, 11.6s)` and `N16L61D9 L2..6 (k=30, 17.4s)`.
4. **`WireSubset` Topological Crossing-Gate Fix:** Our `probe-lns` sanity audit caught suspicious `0.0 ms` UNSATs caused by pure-outside gates being pushed past inline crossing `FixedGate`s. Fixed by keeping all non-`(wset × wset)` gates inline in exact chronological order, guarded by `calibrate_wire_subset_crossing_gates_sound`.
5. **`early_layer_ruin_recreate` 5-Bug Fix (`src/evolver.rs`):** Capping repair temp (`<= 2.5`), preserving `L0`, gentle 1-pair/1-orbit perturbation in `L1..early_layers`, warm-starting `VectorCache`, and relaxing the hard prefix lock (`75% -> 35%`) turned `pool=0` into fresh `O(P)` valid seeds (`N17L72D11: pool=7`, `N14L51D10: pool=4`, `N16L61D9: pool=12`, `N13L46D9: pool=12`, `N20L93D11: pool=3`).
6. **`CnfBuilder::add_clause` Dedup & Tautology Normalization (`src/sat_common.rs`):** Stage 3.3 LRAT checking caught duplicate literals emitted by `dual_symmetric` variable aliasing (e.g. `-4 -4 -117 0` failing `lrat-check` with `multiple literals unassigned`). Adding `normalize_clause` in both `CnfBuilder::add_clause` and `certify_unsat_cnf` flipped **5/5 failing proofs** (and **14/14 total**) to `c VERIFIED`.

---

## Stage 2 & Stage 3: Campaign Telemetry Summary

### 2.1 Aggregated SAT-LNS Windows by Run Phase

| Telemetry CSV | Total | UNSAT | Timeout | Neutral | Improved |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `results/telemetry_stage2_w1.csv` | 62 | 43 | 17 | 2 | 0 |
| `results/telemetry_stage2_w2.csv` | 124 | 72 | 39 | 13 | 0 |
| `results/telemetry_wave3a.csv` | 203 | 120 | 83 | 0 | 0 |
| `results/telemetry_wave3b.csv` | 257 | 152 | 105 | 0 | 0 |
| `results/telemetry_stage3_full.csv` | 349 | 271 | 78 | 0 | 0 |
| **GRAND TOTAL** | **995** | **658** | **322** | **15** | **0** |

### 2.2 Aggregated SAT-LNS Windows by Target

| Target | Baseline | Tier | Windows | UNSAT | Timeout | Neutral | Improved | Best Found |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `N17L71D12` | `(71, d12)` | A | 106 | 70 | 34 | 2 | 0 | `(71, d12)` |
| `N17L72D11` | `(72, d11)` | A | 79 | 42 | 37 | 0 | 0 | `(72, d11)` |
| `N18L77D12` | `(77, d12)` | A | 71 | 44 | 27 | 0 | 0 | `(77, d12)` |
| `N18L78D11` | `(78, d11)` | A | 63 | 39 | 24 | 0 | 0 | `(78, d11)` |
| `N19L85D12` | `(85, d12)` | A | 36 | 23 | 13 | 0 | 0 | `(85, d12)` |
| `N19L86D11` | `(86, d11)` | A | 33 | 21 | 12 | 0 | 0 | `(86, d11)` |
| `N20L91D12` | `(91, d12)` | A | 145 | 89 | 50 | 6 | 0 | `(91, d12)` |
| `N20L93D11` | `(93, d11)` | A | 125 | 70 | 48 | 7 | 0 | `(93, d11)` |
| `N14L51D10` | `(51, d10)` | B | 112 | 82 | 30 | 0 | 0 | `(51, d10)` |
| `N14L52D9` | `(52, d9)` | B | 56 | 43 | 13 | 0 | 0 | `(52, d9)` |
| `N15L56D10` | `(56, d10)` | B | 66 | 48 | 18 | 0 | 0 | `(56, d10)` |
| `N16L61D9` | `(61, d9)` | B | 56 | 45 | 11 | 0 | 0 | `(61, d9)` |
| `N13L46D9` | `(46, d9)` | B | 47 | 42 | 5 | 0 | 0 | `(46, d9)` |

### 2.3 Knuth/Van-Voorhis Wire-Projection Scan (`N=20 -> 13`)

| Target `N` | Published Best | Distinct Projections | Top 5 `(size, depth)` |
| ---: | :--- | ---: | :--- |
| 19 | `(85, 12)` | 39 | `(86,12), (86,12), (86,12), (86,12), (86,12)` |
| 18 | `(77, 12)` | 93 | `(79,12), (79,12), (79,12), (79,12), (79,12)` |
| 17 | `(71, 12)` | 27 | `(72,12), (72,12), (72,12), (72,12), (73,11)` |
| 16 | `(60, 10)` | 96 | `(62,10), (64,11), (64,11), (64,12), (64,12)` |
| 15 | `(56, 10)` | 28 | **`(56,10), (56,10), (56,10), (56,10), (56,10)`** |
| 14 | `(51, 10)` | 72 | **`(51,10), (51,10), (51,10), (51,10), (51,10)`** |
| 13 | `(45, 10)` | 14 | `(47,10), (47,10), (47,10), (47,10), (47,10)` |

All 6 distinct `(56, 10)` `N=15` projections and 6 distinct `(51, 10)` `N=14` projections were attacked directly in Stage 3.1 (`N15`: 48 UNSAT / 18 TO; `N14`: 82 UNSAT / 30 TO).

---

## Stage 3.3: 14/14 Externally Verified LRAT UNSAT Theorems

Every theorem below fixes the first `fixL` layers of the named baseline network, requires strict size reduction (`max_size = record - 1`) within the target depth (using `endgame_adjacent_only = true` and `dual_symmetric` where tagged `_sd`), was solved UNSAT by `nodus` with `PROOF == true`, and passed an **independent `$HOME/bin/lrat-check <cnf> <lrat>` run -> `c VERIFIED`**.

| Proof Tag (`results/lrat_proofs/`) | Base | Fixed Prefix | Depth | Size Cap | Self-Dual | Rounds | Tests | Vars | Clauses | Time (ms) | `lrat-check` |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `N13_d9_L45_fix6L` | `N13L46D9` | 6 layers | 9 | 45 | no | 1 | 34 | 2,138 | 23,070 | 1.6 | `c VERIFIED` |
| `N13_d9_L45_fix5L` | `N13L46D9` | 5 layers | 9 | 45 | no | 2 | 51 | 4,340 | 61,666 | 48.1 | `c VERIFIED` |
| `N13_d9_L45_fix4L` | `N13L46D9` | 4 layers | 9 | 45 | no | 3 | 80 | 8,021 | 138,863 | 958.7 | `c VERIFIED` |
| `N14_d9_L51_fix6L_sd` | `N14L52D9` | 6 layers | 9 | 51 | yes | 1 | 36 | 1,485 | 25,776 | 0.7 | `c VERIFIED` |
| `N14_d9_L51_fix5L_sd` | `N14L52D9` | 5 layers | 9 | 51 | yes | 1 | 59 | 3,396 | 78,537 | 41.7 | `c VERIFIED` |
| `N14_d9_L51_fix4L_sd` | `N14L52D9` | 4 layers | 9 | 51 | yes | 1 | 80 | 5,916 | 155,786 | 611.2 | `c VERIFIED` |
| `N14_d10_L50_fix7L_sd` | `N14L51D10` | 7 layers | 10 | 50 | yes | 1 | 19 | 889 | 13,582 | 0.3 | `c VERIFIED` |
| `N14_d10_L50_fix6L_sd` | `N14L51D10` | 6 layers | 10 | 50 | yes | 1 | 50 | 2,862 | 65,660 | 20.1 | `c VERIFIED` |
| `N14_d10_L50_fix5L_sd` | `N14L51D10` | 5 layers | 10 | 50 | yes | 2 | 84 | 5,917 | 160,760 | 710.9 | `c VERIFIED` |
| `N15_d10_L55_fix7L` | `N15L56D10` | 7 layers | 10 | 55 | no | 1 | 22 | 1,942 | 19,509 | 0.6 | `c VERIFIED` |
| `N15_d10_L55_fix6L` | `N15L56D10` | 6 layers | 10 | 55 | no | 1 | 33 | 3,898 | 52,635 | 74.3 | `c VERIFIED` |
| `N16_d9_L60_fix6L_sd` | `N16L61D9` | 6 layers | 9 | 60 | yes | 1 | 44 | 1,990 | 40,667 | 1.8 | `c VERIFIED` |
| `N16_d9_L60_fix5L_sd` | `N16L61D9` | 5 layers | 9 | 60 | yes | 2 | 65 | 4,249 | 111,780 | 39.7 | `c VERIFIED` |
| `N16_d9_L60_fix4L_sd` | `N16L61D9` | 4 layers | 9 | 60 | yes | 5 | 93 | 7,736 | 232,152 | 1,128.5 | `c VERIFIED` |

*(Plus `N=6 d=4` calibration proof: `lrat_verified=true`, 0.2 ms -> **15/15 total**.)*

---

## Stage 3.4: Tier C Exploratory Probes (`N=18`, Depth 10)

All four self-dual 3-layer prefix probes (`25s` timeout each, `endgame_adjacent_only=true`, 16T `PortfolioSolver`) reached `TIMEOUT` after 5–6 CEGAR rounds (~142–240 tests, 0.87M–1.23M clauses):
- `N18_d10_projN20L3_dual`: `TIMEOUT` (5 rnd, 235 tests, 26,799 vars, 1,199,372 cls, 25.5s)
- `N18_d10_green18L3_dual`: `TIMEOUT` (6 rnd, 230 tests, 26,257 vars, 1,173,477 cls, 25.4s)
- `N18_d10_fromN18L78_L3_dual`: `TIMEOUT` (5 rnd, 240 tests, 27,353 vars, 1,229,652 cls, 25.4s)
- `N18_d10_green2_dual`: `TIMEOUT` (5 rnd, 142 tests, 19,597 vars, 870,996 cls, 25.3s)

---

## Live Visualis Telemetry & Next High-ROI Steps

- **Live experiment IDs:** `sortnet-wave3a-tier-a`, `sortnet-wave3b-tier-a`, `sortnet-stage3-tier-bc` (`rejected=0`, `stale=0`, `visualis validate --check-layout` `EXIT 0`).
- **Next high-leverage directions for unattended `a2` runs:**
  1. **Long-horizon `a2` diversification** on `N=19`/`N=20`/`N=18`: hours-scale `early_layer_ruin_recreate` (`sd=false`, `slack=2..4`) + multi-hop `NeutralJump` chains feeding `self_dual` / asymmetric 4L–6L `nodus` SAT-LNS.
  2. **Push LRAT subproblem frontiers deeper:** `N13_d9_L45_fix3L`, `N14_d9_L51_fix3L_sd`, `N14_d10_L50_fix4L_sd`, `N16_d9_L60_fix3L_sd` (with longer `nodus` budgets, and asymmetric checks to lift the `dual_symmetric` restriction).
  3. **Targeted `N=18 d10` SAT:** Longer `nodus` 16T runs with `greedy |O(P)|-min` self-dual 3L–4L prefixes and `L0..L2` symmetry-orbit enumeration.
  4. **Cleanup verified:** `/tmp/sortnet-research/` deleted; `../nodus` strictly untouched at `042bb90`.
