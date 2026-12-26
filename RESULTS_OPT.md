# `sortnet` Optimization & 7950X3D Topology Campaign (`RESULTS_OPT.md`)

- **Host**: AMD Ryzen 9 7950X3D (1 socket, 16 physical / 32 logical CPUs, `amd-pstate-epp`)
  - **CCD0 (96 MiB 3D V-Cache)**: physical `[0..=7]`, SMT `[16..=23]`
  - **CCD1 (32 MiB L3)**: physical `[8..=15]`, SMT `[24..=31]`
- **Baseline**: `311e923` (`A0` Phase 0 instrumentation + benchmark harness at `7b81ac1`)
- **Final (`AN`)**: `9247763` (`nodus` untouched read-only path dep @ `042bb90`)
- **Verification**: `cargo test --release`: **0 warnings**, **36/36 PASS** (`28` lib + `8` `sat_calibration`, incl. `N=6 d4` `$HOME/bin/lrat-check` proof, `N=17 72->71`, `N=14 52->51`, `WireSubset` crossing gates, `Base3Table5` L0-reduced vs `2^N`, CSR stack normalize, LPT parity, `CegarSelector`, and `LratPool` parallel PHP UNSAT). Zero spurious UNSATs across all sweeps.
- **Benchmark Harness**: `src/bin/bench_suite.rs` (pure Rust, zero external crates, built strictly from `baselines/known_best.json`, 100 ms `/proc/stat` per-CPU sampler, clean `taskset` subprocess per scheduling mode).

---

## 1. Commit Progression & A/B Gate Summary

| Stage | Commit | Status | Summary | Headline Measured Impact |
|---|---|---|---|---|
| **`A0`** | `7b81ac1` | Baseline | `LnsPhaseTimers`, `bench_suite` (`S1`/`S2`/`S3`), baseline CSVs | `S1 seq`: `135.17s` (`0.533 win/s`), `avg=5.84`, **`p50=1.00`**, **`stall=64.3%`** |
| **`A1`** | `71426d7` | **ACCEPTED** | `src/topology.rs` sysfs CCD discovery/pinning, wait-free `AtomicUsize` LPT work-stealing queue, 2-stage LNS batch runner, CLI `--sched` | `S1 flat16-lpt`: **`10.68s` (`12.66×`!)**, `avg=13.82`, `p50=16.00`, `stall=4.7%`; LPT `-24.7%` tail idle |
| **`A3`** | `a8e811a` | **ACCEPTED** | Exact `Base3Table5` L0-reduced verifier, block-major `[blk][wire]` `BubbleCache`/`VectorCache`, O(n) single-lane swap, zero-alloc `UndoOp`, cache-line padded `SharedState`, `NetworkSink` | `S3 hunter_N18`: **`11.35×–11.64×`** (`0.207->2.408 Mst/s`); `hunter_N20`: **`11.83×–12.19×`** (`0.037->0.451 Mst/s`); `ruin_N17`: **`+6%–7%`** |
| **`A2`** | `97312e9` | **ACCEPTED** | `freeze_vars` on incremental topology vars, flat CSR `CnfBuilder` + stack `[Lit; 16]` normalize, zero-mirror 1T mode, stack `[Signal; 32]` wire buffers | `S1 cnf_ms`: **`-24.5%..-37.4%`**, `sat_ms`: `-1.7%..-3.2%`, **`+1 UNSAT` on all 3 modes**; `S2 1t`: 8/8 cases faster (`cnf -28%..-38%`) |
| `A2_nosym` | — | **REVERTED** | `use_sym_break=false` on escalated `S2 16t-phys` | `N17 L3..6` slower (`6291ms` vs `5874ms`); no clear win -> kept `use_sym_break=true` default (`--no-sym-break` flag retained) |
| `A4` | — | **HOLD / TUNED** | `CegarSelector` with `prefer_minimal_inversions=true, new_invs*6` | `op_extract` **`12.6×`**, Group C `sum_r 166->144`, `flat16-lpt` `10.20s`, **BUT** `p50 +32%..+41%`, `ccd0-8t` `53->50 UNSAT`, `S2 1t` `85.75->89.38s` |
| `A4b` | — | **REVERTED** | `CegarSelector` with `prefer_minimal_inversions=false, new_invs*3` | `p50` recovered (`548.7ms`), **BUT** `ccd0-8t` `53->51 UNSAT`, `sat_ms +3%..+4%`, `S2 1t` `85.75->91.32s` (`2->1 UNSAT`) |
| **`A4c` (`A4`)** | `9247763` | **ACCEPTED** | All `A4` engineering wins (`network.rs`, `CegarSelector::extract_op_and_failing_ps` + `analyze_entry_set_swar`, `lrat_pool.rs`, live `split-ccd` `NetworkSink`), default selector kept `sat_common::select_diverse_vectors` | **`op_extract_ms`: `11.6×–12.6×`** (`90–98ms -> 7.2–8.4ms`); 100% parity with `A2` (`ccd0-8t` `53/53 UNSAT`, `flat16-lpt` `10.55s`, `sat_ms` `140.4s`) |

---

## 2. Phase 0 Root-Cause Breakdown (`A0 S1 seq`, 72 windows)

- **Wall**: `135.17s` (`0.533 win/s`, `UNSAT=58`, `TO=14`, `esc=24`, `p50=432.0ms`, `p90=5185.3ms`, `max=6936.9ms` on a `5s` budget).
- **Phase Sums**: `op=87.4ms` (0.06%), `cnf=719.3ms` (0.53%), `pre=3574.7ms` (`prefork=3301.4ms`, 2.6%), `sat=130233.0ms` (96.3%), `ver=113.2ms` (0.08%), `bar=0.0ms`.
- **CPU (`/proc/stat`, 1350 × 100 ms)**: `avg=5.84` (`ccd0=2.51`, `ccd1=3.33`), `p10=1.00`, **`p50=1.00`**, `p90=16.00`, `max=17.40`, **`stall_pct=64.3%`**.
- **Escalation Tax (`A0 S2`)**:
  - `N17L71D12 L3..6`: 1T incremental (`5,499ms`) **beat `8t-ccd0` (`6,916ms`, +25.8%), `16t-phys` (`6,391ms`, +16.2%), and `8t-ccd1` (`8,645ms`, +57.2%)**.
  - `N18d10_N18D11_3L`: `t_pre_ms=1,287.1ms` (`prefork=1,204.6ms`, 8.3% of the 15.5s window).
- **`A0 S3` `sorter_hunter_walk` Cliff**:
  - `hunter_N18`: `300.7k` `full_verifies` on `3.11M` steps (**9.7%**) -> `0.207 Mst/s`.
  - `hunter_N20`: `67.2k` `full_verifies` on `595k` steps (**11.3%**) -> `0.040 Mst/s` (**178× slower** than `ruin` at `7.134 Mst/s`).

---

## 3. Full CCD & Scheduling Experiment Matrix (`A0` vs `AN = 9247763`)

### `S1` — Mixed SAT-LNS Throughput (72 windows, `window_timeout_ms=5000`, `Layer`, `ReduceSize{1}`)

| Build / Mode | Wall (s) | Speedup | `win/s` | `UNSAT` | `UNSAT/s` | `TO` | `esc` | `op_ms` | `cnf_ms` | `sat_ms` | `p50` (ms) | `avg_busy` (`c0,c1`) | `stall%` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A0 seq` | `135.17` | `1.00×` | `0.533` | `58` | `0.429` | `14` | `24` | `87.4` | `719.3` | `130,233` | `432.0` | `5.84` (`2.51,3.33`) | `64.3%` |
| `AN flat16` | `10.75` | `12.57×` | `6.697` | `53` | **`4.930`** | `19` | `0` | **`5.7`** | `687.8` | `138,232` | `496.7` | `13.25` (`7.22,6.03`) | **`1.9%`** |
| **`AN flat16-lpt` (`A4c`)** | **`10.55`** | **`12.81×`** | **`6.822`** | `50` | `4.739` | `22` | `0` | `8.2` | `885.5` | `140,407` | `576.9` | **`13.38`** (`6.43,6.95`) | `4.7%` |
| `AN ccd0-8t-lpt` (`A4c`) | `19.21` | `7.04×` | `3.748` | `53` | `2.759` | `19` | `0` | `8.4` | `713.0` | **`135,584`** | **`488.6`** | `7.18` (`7.14,0.04`) | `9.4%` |
| `AN ccd1-8t-lpt` (`A4c`) | `20.14` | `6.71×` | `3.575` | `50` | `2.483` | `22` | `0` | `7.2` | **`677.0`** | `142,041` | `544.0` | `7.21` (`0.09,7.12`) | `4.5%` |
| `AN dual16` (8×2T) | `24.01` | `5.63×` | `2.998` | `49` | `2.041` | `23` | `25` | `10.7` | `814.2` | `165,823` | `571.8` | `6.83` (`6.80,0.03`) | `7.9%` |
| `AN flat16-2stage` | `114.95` | `1.18×` | `0.626` | **`57`** | `0.496` | `15` | `19` | `6.3` | `679.8` | `136,189` | `589.9` | `7.19` (`3.21,3.98`) | `53.4%` |
| `AN ccd0-8t-2stage` | `117.65` | `1.15×` | `0.612` | **`57`** | `0.484` | `15` | `18` | `6.5` | `657.9` | `135,331` | `486.5` | `4.33` (`4.29,0.03`) | `51.0%` |

**7950X3D Findings**:
- `AN flat16` / `flat16-lpt` delivers **`12.6×–12.8×` wall speedup** and **`11.5×` more `UNSAT/s`** (`0.429 -> 4.930/s`) while slashing `stall_pct` from `64.3%` to `1.9%–4.7%`.
- **CCD0 96 MiB V-Cache wins concurrent SAT-LNS**: `ccd0-8t-lpt` (`19.21s`, **`53 UNSAT`**, `sat=135.6s`) beats `ccd1-8t-lpt` (`20.14s`, `50 UNSAT`, `sat=142.0s`) — **-4.6% wall, +3 UNSAT**.
- **`dual16` exposes `nodus::SHARED_POOL` serialization**: `ccd1` stayed at `0.03` cores because `SHARED_POOL` pinned/contended on CCD0 (`24.01s`, `esc=25`, `pre=3,513ms`).
- **`2stage` recovers `57/72 UNSAT`** (`-17.5s` vs `A0`) but Stage-2 spends `104s` for only `+4..+7` extra proofs over Stage-1's `10.5s`.

### `S2` — Hard Single-Window Scaling (8 cases, clean `taskset` process per mode)

| Mode | `A0` Wall | `AN` Wall | `A0->AN` `N17 L3..6` | `A0->AN` `N18 L4..7` | `A0->AN` `N20 L5..9` | Avg Busy (`AN`) |
|---|---:|---:|---:|---:|---:|---:|
| `1t` (CCD0 inc) | `86.09s` | **`85.86s`** | `5,499 ->` **`5,431ms`** UNSAT | `2,078 ->` **`2,045ms`** UNSAT | TO -> TO | `1.09` |
| `8t-ccd0` (V-Cache) | `88.03s` | `90.28s` | `6,916 -> 7,070ms` UNSAT | `2,068 -> 2,051ms` UNSAT | TO -> TO | `5.37` |
| `8t-ccd1` (32 MiB L3) | `89.65s` | `89.23s` | `8,645 ->` **`6,250ms`** UNSAT | `1,880 ->` **`1,865ms`** UNSAT | TO -> TO | `5.52` |
| `16t-phys` (`0-15`) | `85.38s` | `88.23s` | `6,391 -> 6,539ms` UNSAT | `1,880 -> 1,874ms` UNSAT | UNSAT `9.50s` -> TO | `10.08` |

*(Note: on single-thread `N18 L4..7`, CCD1 high-clock beats CCD0 by **9.1%**, `1,865ms` vs `2,051ms`. On `A0 8t` portfolio `N17 L3..6`, CCD0 beat CCD1 by 25.0%.)*

### `S3` — Evolver Throughput & Cross-CCD Interference (15.0 s each)

| Mode | `hunter_N18` (`A0 -> AN`, Speedup) | `hunter_N20` (`A0 -> AN`, Speedup) | `ruin_N17_el3` (`A0 -> AN`, Speedup) | Concurrent CCD0 `S1` Grp B |
|---|---|---|---|---|
| **`8t-ccd1`** | `0.207 ->` **`2.417 Mst/s`** (**`11.68×`**, `dist 29->64`) | `0.040 ->` **`0.469 Mst/s`** (**`11.73×`**, `val 1950->7689`) | `7.134 ->` **`7.521 Mst/s`** (**`1.05×`**) | — |
| `8t-ccd0` | `0.192 -> 2.234 Mst/s` (`11.64×`, `dist 27->64`) | `0.037 -> 0.444 Mst/s` (`12.00×`, `val 1915->7281`) | `6.656 -> 7.058 Mst/s` (`1.06×`) | — |
| **`16t-phys`** | `0.391 ->` **`4.428 Mst/s`** (**`11.32×`**, `dist 47->64`) | `0.070 ->` **`0.837 Mst/s`** (**`11.96×`**, `val 3783->15764`) | `13.354 ->` **`14.131 Mst/s`** (**`1.06×`**) | — |
| **`split-ccd`** | `0.202 ->` **`2.346 Mst/s`** (**`11.61×`**, `-2.9%` vs iso) | `0.039 ->` **`0.464 Mst/s`** (**`11.90×`**, `-1.1%` vs iso) | `6.984 ->` **`7.346 Mst/s`** (**`1.05×`**, `-2.3%` vs iso) | **`8.57s`, `3.269 win/s`, `23/28 UNSAT`** (vs `A0`: `9.07s`, `22/28`) |

- **CCD1 beats CCD0 by `+5.6%..+8.2%`** across all 3 SWAR evolver workloads.
- **Cross-CCD interference in `split-ccd` is only `-1.1%..-2.9%`** while CCD0 simultaneously runs full 8-core SAT-LNS!

---

## 4. Real-Data Payoff Validation (`AN = 9247763`, ~3 min bounded run)

1. **`campaign batch-lns --sched flat16 --win-timeout-ms 12000 --no-escalate`** (53 real Tier A/B windows across 6 targets in **`72.5s` total**):
   - `N14L51D10`: `8` windows, `12.0s`, **`7 UNSAT / 1 TO`**
   - `N16L61D9`: `7` windows, `12.0s`, **`5 UNSAT / 2 TO`**
   - `N17L71D12`: `10` windows, `12.1s`, **`6 UNSAT / 4 TO`**
   - `N18L77D12`: `10` windows, `12.1s`, **`4 UNSAT / 6 TO`**
   - `N19L86D11`: `9` windows, `12.2s`, **`4 UNSAT / 5 TO`**
   - `N20L93D11`: `9` windows, `12.1s`, **`4 UNSAT / 5 TO`**
   - Totals: **`30 UNSAT / 23 TO / 0 IMP`** in `72.5s`.
2. **Live `split-ccd` (`campaign batch-lns --sched split-ccd`, CCD0 SAT-LNS + CCD1 `NetworkSink` evolver)**:
   - `N17L71D12`: `6 UNSAT / 4 TO` in `12.1s` + `1.53M` evolver steps (`pool=8`)
   - `N18L77D12`: `4 UNSAT / 6 TO` in `12.1s` + `2.66M` evolver steps (`pool=8`)
   - `N20L93D11`: `4 UNSAT / 5 TO` in `12.1s` + `0.60M` evolver steps (`pool=8`)
3. **30 s Retry of `S1` Group C (`20` hard early windows, `flat16-lpt`)** — **`31.41s` wall-clock (`10/20 UNSAT`)**:
   - **Flipped 3 previously timed-out `A0` windows to `UNSAT`**:
     - `N14L51D10 L2..6` (`sd=T`): `A0 TIMEOUT (5.1s)` -> **`AN UNSAT (29.3s, 7r, 181t, 357k cls)`**
     - `N14L52D9 L1..4` (`sd=T`): `A0 TIMEOUT (6.9s)` -> **`AN UNSAT (17.5s, 11r, 319t, 471k cls)`**
     - `N20L93D11 L5..9` (`sd=T`): `A0 TIMEOUT (6.7s)` -> **`AN UNSAT (18.8s, 6r, 156t, 605k cls)`**

---

## 5. Recommended Production Usage (Ryzen 9 7950X3D)

- **Broad SAT-LNS sweeps**: `--sched flat16` (16×1T incremental, LPT work-stealing, **`12.8×` faster**, **`11.5×` more `UNSAT/s`**, `stall < 5%`).
- **Simultaneous exploration + proving**: `--sched split-ccd` (CCD0 `0-7` V-Cache SAT-LNS + CCD1 `8-15` high-clock `A3` SWAR evolver, `< 3%` cross-CCD interference).
- **Single ultra-hard window**: `16t-phys` portfolio ONLY after a 1T incremental stage times out (avoids the `prefork` / re-solve tax on windows 1T can finish alone).
- **Avoid**: `dual16` (serialized inside `nodus::SHARED_POOL` onto CCD0).

## 6. Generated Benchmark CSVs (`results/`)

- `bench_A0_s1_seq.csv`, `bench_A0_s2_{1t,8t-ccd0,8t-ccd1,16t-phys}.csv`, `bench_A0_s3_{8t-ccd1,8t-ccd0,16t-phys,split-ccd}.csv`
- `bench_A1_s1_{flat16,flat16-lpt,ccd0-8t-lpt,ccd1-8t-lpt}.csv`
- `bench_A2_s1_{flat16-lpt,ccd0-8t-lpt,ccd1-8t-lpt}.csv`, `bench_A2_s2_{1t,8t-ccd0,16t-phys}.csv`, `bench_A2_nosym_s2_16t-phys.csv`
- `bench_A3_s3_{8t-ccd1,8t-ccd0,16t-phys}.csv`
- `bench_A4_s1_{flat16-lpt,ccd0-8t-lpt,ccd1-8t-lpt}.csv`, `bench_A4_s2_1t.csv`, `bench_A4b_*`, `bench_A4c_*`
- `bench_AN_s1_{flat16,flat16-2stage,ccd0-8t-2stage,dual16}.csv`, `bench_AN_s2_{1t,8t-ccd0,8t-ccd1,16t-phys}.csv`, `bench_AN_s3_{8t-ccd1,8t-ccd0,16t-phys,split-ccd}.csv`, `bench_AN_grpC30_s1_flat16-lpt.csv`
