# Visualis / Sortnet Wave 2 Results

**Baseline:** `master` @ `0d20b23` (`51/51` tests, `0` warnings)  
**Final:** `master` @ `597ab8c` (`61/61` tests, `0` warnings, before this docs commit)  
**Host Constraints:** Foreground benchmarks (`<= 5 min` each), isolated `--out-dir` and `--visualis-spool` under `/tmp/sortnet-wave2/`, `Cargo.lock` unstaged, `/home/user/DEV/nodus` and `/home/user/DEV/visualis` untouched, zero `a2 submit` / `tmux` jobs.

## Commit Log (`0d20b23..597ab8c`)

| Commit | Scope | Status |
|---|---|---|
| `8065a36` | `feat(lns): add external Knuth Ex. 16 suffix orbit {S_pi} (P4a)` | Accepted |
| `220d405` | `feat(marathon): add 4D MAP-Elites, N20->N19 projection watcher, and CompressDepth mode (P4b+P4c)` | Accepted |
| `378b0de` | `fix(marathon): use mode-aware comparison for CCD1 burst best in CompressDepth` | Accepted |
| `5f0082a` | `test(marathon): populate distinct MAP-Elites cells in single-flight refill test` | Accepted |
| `f47be0b` | `test(wave2): add P4a/P4b/P4c soundness tests` | Accepted |
| `47542a0` | `fix(marathon): forward baselines-dir, default depth max-window-k=30, warn on empty windows` | Accepted |
| `0764837` | `feat(lns,marathon): add odd-N NearSelfDual symmetry mode (P5a)` | **Reverted** (`21d098d`) |
| `a3851e8` | `feat(lns,marathon): add layer-interleaved late WireSubset cones (P5b)` | Accepted |
| `21d098d` | `revert(p5a): remove odd-N NearSelfDual after Gate P5 rejection (keep P5b late cones)` | Revert |
| `ed9374e` | `fix(map-elites): calibrate 4D descriptor bins for N18-N20` | Accepted |
| `597ab8c` | `test(wave2): add P5b late-cone soundness tests` | Accepted |

## Verification & Visualis Checks

- **Final test suite (`597ab8c`, `cargo test --release` + `cargo build --release`):** **61/61 passed, 0 warnings**
  - Unit tests (`src/lib.rs`): `38/38`
  - `tests/sat_calibration.rs`: `13/13`
  - `tests/wave2_soundness.rs`: `10/10` (`P4a`, `P4b`, `P4c`, `P5b`)
- **Final Visualis `validate --check-layout` (isolated spools, winning `14+2` split):**
  - `ReduceSize` (`N20L93D11`, 15s, `--late-cones --late-cones-max 2 --knuth-orbit 4`): **`EXIT 0`**, `windows=93`, `unsat=66` (`263.3/m`), `neutral=26`, `knuth_attempts=76`, `map_elites_cells=6/96`.
  - `CompressDepth` (`N20L91D12`, 15s, `--mode depth --delta 1 --knuth-orbit 4`, omitting `--max-window-k`): **`EXIT 0`**, auto-defaulted `max_window_k=30`, `windows=79`, `unsat=32` (`127.4/m`), `neutral=14`, `knuth_attempts=40`, `map_elites_cells=4/96`.
  - Earlier Gate `P4` dry run caught that `--layer-spans 4 --max-window-k 25` filtered out 100% of `N20L91D12` 4L windows (min 4L `k=26`), yielding `windows=0, basins_swept=4102`; fixed in `47542a0`.

## Stage 1 Baselines (`0d20b23`, `14+2`, 60s, `--rng-seed 123456789`)

| Metric | Baseline A (`N20L93D11`) | Baseline B (`N19L86D11`) |
|---|---:|---:|
| Elapsed | `60.08s` | `60.03s` |
| Peak `VmHWM` (total / per-SAT) | `526.8 MiB` (`37.6`) | `751.9 MiB` (`53.7`) |
| `/usr/bin/time` MaxRSS | `525.3 MiB` | `751.9 MiB` |
| Steady med `VmRSS` (`t>=10s`) | `489.4 MiB` (`35.0`) | `668.6 MiB` (`47.8`) |
| `UNSAT/min` (`UNSAT` / `%`) | `259.7/m` (`260` / `67.0%`) | `155.9/m` (`156` / `47.4%`) |
| `windows/min` (`windows`, `TO`) | `387.5/m` (`388`, `128 TO`) | `328.8/m` (`329`, `173 TO`) |
| `neutral/min` (`neutral`) | `119.8/m` (`120`) | `59.0/m` (`59`) |
| `basins_fed` / `basins_swept` | `152` / `43` | `122` / `46` |
| `early_prefixes` | `8` | `32` |
| CCD1 `Mst/s` (`moves`) | `1.483` (`89.1M`) | `1.598` (`96.0M`) |
| `improved` / `records` | `0` / `0` | `0` / `0` |

## Gate `P4` A/B (`5f0082a`, `N20L93D11`, `14+2`, `3L`, `k<=25`, `5s TO`, 60s)

| Metric | Base A (`0d20b23`) | `P4` `orb0` | `P4` `orb4` |
|---|---:|---:|---:|
| Peak `VmHWM` (total / per-SAT) | `526.8 MiB` (`37.6`) | `512.3 MiB` (`36.6`) | `505.4 MiB` (`36.1`) |
| Steady med `VmRSS` (`t>=10s`) | `489.4 MiB` (`35.0`) | `485.9 MiB` (`34.7`) | `481.4 MiB` (`34.4`) |
| `UNSAT/min` (`UNSAT` / `%`) | `259.7/m` (`260` / `67.0%`) | `261.7/m` (`262` / `66.8%`) | `197.9/m` (`198` / `65.3%`) |
| `windows/min` (`win`, `TO`) | `387.5/m` (`388`, `128`) | `391.6/m` (`392`, `130`) | `302.8/m` (`303`, `105`) |
| `neutral/min` (`neutral`) | `119.8/m` (`120`) | `122.9/m` (`123`) | `89.9/m` (`90`) |
| `knuth_attempts` / `hits` | n/a | `0` / `0` | `308` / `0` (`611` total solves) |
| `map_elites_cells` / `early_pref` | n/a / `8` | `10/96` / `7` | `11/96` / `6` |
| `basins_fed` / `swept` | `152` / `43` | `162` / `46` | `121` / `36` |
| CCD1 `Mst/s` (`moves`) | `1.483` (`89.1M`) | `1.057` (`63.5M`) | `2.878` (`172.8M`) |
| `records` / `proj_hits` | `0` / n/a | `0` / `0` | `0` / `0` |

### Gate `P4` Live `CompressDepth` Probes (`5f0082a`, `14+2`, `4L`, `orb4`, 60s)

| Target | `δ` / `k<=` | `win` | `UNSAT` (`rate`, `%`) | `TO` | `neut` | `orb` | `cells` | `fed`/`swept` | `CCD1` | `MaxRSS` | `rec` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `N20L91D12` | `δ+1` / `30` | `289` | `126` (`125.9/m`, `43.6%`) | `163` | `54` | `197/0` | `10/96` | `153`/`27` | `1.102` | `841.0 MiB` | `0` |
| `N18L77D12` | `δ0` / `27` | `299` | `127` (`126.9/m`, `42.5%`) | `172` | `0` | `225/0` | `3/96` | `16`/`25` | `2.458` | `810.4 MiB` | `0` |

## Gate `P5` A/B & Rejected Ledger (`N19L86D11`, `14+2`, `3L`, `k<=25`, `5s TO`, `orb0`, 60s)

*(On odd `N`, `--self-dual auto` mapped strictly to `SymmetryMode::None`, identical to Arm 1.)*

| Metric | Base B (`0d20b23`) | Arm 1 (`off`) | Arm 2a (`near b=3 lag0`, **REJ**) | Arm 2b (`near b=3 lag1`, **REJ**) | Arm 3 (`late-cones 2`, `a3851e8`) | Final (`597ab8c`, calibrated bins) |
|---|---:|---:|---:|---:|---:|---:|
| Peak `VmHWM` (total / per-SAT) | `751.9 MiB` (`53.7`) | `731.7 MiB` (`52.3`) | `518.8 MiB` (`37.1`) | `484.0 MiB` (`34.6`) | `704.8 MiB` (`50.3`) | `739.9 MiB` (`52.8`) |
| Steady med `VmRSS` (`t>=10s`) | `668.6 MiB` (`47.8`) | `697.2 MiB` (`49.8`) | `473.8 MiB` (`33.8`) | `446.8 MiB` (`31.9`) | `667.0 MiB` (`47.6`) | `689.6 MiB` (`49.3`) |
| `UNSAT/min` (`UNSAT` / `%`) | `155.9/m` (`156` / `47.4%`) | `144.9/m` (`145` / `45.3%`) | `163.8/m` (`164` / `49.4%`) | `129.9/m` (`130` / `42.5%`) | **`240.8/m` (`241` / `59.1%`)** | **`234.8/m` (`235` / `58.5%`)** |
| `windows/min` (`win`, `TO`) | `328.8/m` (`329`, `173`) | `319.7/m` (`320`, `175`) | `331.6/m` (`332`, `168`) | `305.8/m` (`306`, `176`) | **`407.6/m` (`408`, `167`)** | **`401.7/m` (`402`, `167`)** |
| `neutral/min` (`neutral`) | `59.0/m` (`59`) | `58.9/m` (`59`) | **`0.0/m` (`0`)** | **`0.0/m` (`0`)** | **`88.9/m` (`89`)** | **`103.9/m` (`104`)** |
| `basins_fed` / `swept` | `122` / `46` | `144` / `45` | `110` / `47` | `107` / `43` | `183` / `45` | `176` / `44` |
| `early_prefixes` / `cells` | `32` / n/a | `34` / `2/144` | `31` / `2/144` | `31` / `2/144` | `33` / `2/144` | `31` / **`9/144`** |
| CCD1 `Mst/s` (`moves`) | `1.598` (`96.0M`) | `1.274` (`76.5M`) | `1.292` (`77.6M`) | `1.279` (`76.8M`) | `1.293` (`77.7M`) | `1.286` (`77.3M`) |
| `records` / `proj_hits` | `0` / n/a | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` | `0` / `0` |

- **Accepted — `P5b` Late `WireSubset` Cones (`L5..end`, `<= 5` crossings):**
  - Gate `P5` Arm 3 (`a3851e8`): `90` cone windows (`56` UNSAT + `32` NEUTRAL + `2` TO; `88/90 = 97.8%` Phase-A UNSAT, `35.6%` neutral jumps); `+66.2%` `UNSAT/min` vs Arm 1 (`+54.5%` vs Base B).
  - Final (`597ab8c`, calibrated MAP-Elites bins): `map_elites_cells` jumped **`2/144 -> 9/144` (`4.5x`)**; `88` cone windows (`38` UNSAT + `49` NEUTRAL + `1` TO; **`87/88 = 98.9%` Phase-A UNSAT, `55.7%` neutral jumps, `1.1%` TO**); `neutral=104` (**`+76.3%` vs Base B**), `UNSAT/min=234.8/m` (**`+50.6%` vs Base B**).
- **Rejected & Reverted — `P5a` Odd-N `NearSelfDual` (`b=2..4`, fixed reversal `i <-> n-1-i`):**
  - Reverted in `21d098d`. Both `lag0` (`+13.0%` UNSAT/m, `-212.9 MiB` RSS) and `lag1` (`-10.4%` UNSAT/m, `-247.7 MiB` RSS) produced **`neutral=0`** because `N19L86D11` / `N19L85D12` 3L windows have mirror defect `d_nm = 12..23` (`d_lag1_nm = 13..19`) under fixed reversal; restricting `b <= 3` only proved restricted UNSAT on an infeasible neighborhood.

## Optimal CCD Split Check (`597ab8c`, `N20L93D11`, `--late-cones --late-cones-max 2 --knuth-orbit 4`, 60s each)

| Split (`CCD0 \| CCD1`) | Peak `VmHWM` (total / per-SAT) | Steady med `VmRSS` | `UNSAT/min` (`UNSAT` / `%`) | `win` (`TO`) | `neut` | `orb` | `fed`/`swept` | `cells` / `early` | `CCD1 Mst/s` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `8+8` (`0-7 \| 8-15`) | `321.1 MiB` (`40.1`) | `295.3 MiB` | `148.0/m` (`148` / `71.8%`) | `206` (`58`) | `69` | `174/0` | `268`/`19` | `11/96` / `19` | `9.298` |
| `12+4` (`0-7,8-11 \| 12-15`) | `469.8 MiB` (`39.2`) | `442.8 MiB` | `230.9/m` (`231` / `73.1%`) | `316` (`85`) | `104` | `291/0` | `227`/`27` | `8/96` / `10` | `3.888` |
| **`14+2` (`0-7,8-13 \| 14-15`)** | `524.0 MiB` (`37.4`) | `507.1 MiB` | **`265.8/m` (`266` / `73.7%`)** | **`361`** (`95`) | **`109`** | **`324/0`** | `151`/`32` | `8/96` / `16` | `2.808` |

**Winning Split: `14+2` (`0-7,8-13` / `14-15`)** — **`1.80x`** `UNSAT/min` vs `8+8` and **`1.15x`** vs `12+4`, while keeping basin feed well ahead of consumption (`151` fed vs `32` swept). Even with `--knuth-orbit 4` active (`324` extra `{S_π}` solves/min), `14+2` with `--late-cones` beat the `0d20b23` Baseline A (`265.8/m` vs `259.7/m`, `73.7%` vs `67.0%`, `2.808` vs `1.483` CCD1 `Mst/s`, `-2.8 MiB` peak RSS).

## Unverified / Open Items

- No new world records (`N20L93D11`, `N20L91D12`, `N18L77D12`, `N19L86D11`) were found during these 60-second gate runs (`records=0`, `proj_hits=0`). Long-horizon marathon runs on the winning `14+2` configuration with `--late-cones --late-cones-max 2` remain future work.
