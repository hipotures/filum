# Round-two early abort

The split-CCD marathon accepts `--early-abort off|observe|active`.
The default is **off**. Use **observe** to collect evidence without cutting
any window. The optional Visualis v6 panel shows decision counts, scores,
the threshold, signed standardized coefficients, at-risk outcomes and retries.
Ordinary marathons keep v5. Solver profiles remain assigned by worker.

The Ridge implementation and dashboard are adapted from dd7ad81. The frozen
calibration data in `src/adaptive/s1.csv` are the 39 primary S1 arm 0, pass 0
windows that needed a third round (24 timeouts, 15 UNSAT). Features are
recorded immediately after solve two. The last eight use log1p. All 13 are
standardized with population standard deviations. Lambda is 10 with a free
intercept. The unbounded linear score targets a timeout within the original
budget. The model fits once on first use and never trains on censored retries
or SAT validation outcomes.

**Active** applies only to the base single-thread layer solve when a third
round is required and the window budget exceeds 800 ms. At score >= 1.0,
it limits subsequent rounds to 800 ms from the start of the window, or defers
immediately if that time has passed. Completed answers are retained. The
worker replays the same window and seed once with the controller disabled
after at most one intervening window. Each worker has one slot. A deferral
does not count as a completed window. Target epoch changes and shutdown
can expire pending work. Near the end of a run the worker prioritizes retries
and stops accepting new deferrals. The marathon deadline still applies.
Replaying from scratch costs extra work. No active throughput gain is established.

## Positive controls

Run from the repository root on a host with CPUs 0 through 13 available.

```bash
cargo run --release --example early_abort_controls -- 14 > controls.csv
cargo run --release --example early_abort_controls -- 14 --interior-depth > depth.csv
```

The catalog covers N14 through N20. The first suite repeats one or two
comparators, with reduction and tail compression objectives. The second
duplicates a matching inside a four-layer window, leaving a known three-layer
witness and a nonempty suffix. Both suites verify returned improvements with
SWAR and independent scalar checks. Case construction, CPU mapping, solver
profile and seeds are fixed. Timing features and budget boundaries can vary.

Agent Angel tests 398c68ea-a348-429e-a9e8-ae2104e9f7c3 and
f43fbaea-4ad3-42ec-b342-3639e1d32831. Counts are attempts, including
paired configurations of the same network. SAT is a verified improvement
found with the original 5 s budget. The next two columns count the subset
scored and the subset still open at the 800 ms cap. The last two columns
count projected interruptions among SAT successes, before retry.

| Suite | Attempts | SAT | Scored SAT | Past cap | >= 0.9 | >= 1.0 |
|---|---:|---:|---:|---:|---:|---:|
| 3L 16/24 | 148 | 115 | 53 | 15 | 0 | 0 |
| 3L 16/16 | 148 | 120 | 63 | 21 | 0 | 0 |
| 4L 32/16 | 148 | 83 | 38 | 21 | 0 | 0 |
| Interior 4L 32/16 | 138 | 95 | 66 | 19 | 3 | 0 |
| Total | 582 | 413 | 220 | 76 | 3 | 0 |

All 231 successful reductions and 87 successful tail compressions survived
both gates. At 0.9, the three failures among 95 interior depth improvements
were N18L77D12 L5, N19L85D12 L6 and N20L91D12 L3. All three interrupted
on replay and recovered after one full-budget retry. At 1.0 no confirmed
success was lost. Of 73 additional stress replays with the score gate forced
open, 72 interrupted and recovered, and one completed directly.

All 582 inputs have constructed witnesses. The 169 baseline timeouts are
censored for the measured loss rate. Of those, 75 would have been deferred
at 0.9 and 55 at 1.0. Across *all* known satisfiable attempts, the corresponding
deferral counts are 78/582 and 55/582. Zero observed loss at 1.0 gives no
guarantee on future record candidates.

## Live comparison

The second Agent Angel test paired N20L93D11 at 14+2, CPUs 0-13 and 14-15,
3L, k <= 25, seed 123456789, 5 s window budget, two late cones, orbit 4.
The observe build used an isolated 16/16 override. The [geometry benchmark](CEGAR_GATES.md)
selected 16/24 for the repository default.

| Arm | Wall s | Windows | UNSAT | UNSAT/min | Timeouts | Neutral | Sweeps | Records |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| a211a91 24/12 | 300.06 | 1796 | 1281 | 256.15 | 515 | 457 | 234 | 0 |
| 16/16 observe | 300.06 | 1797 | 1332 | 266.35 | 465 | 596 | 158 | 0 |

One pair yielded +3.98% UNSAT/min and -32.48% sweeps. Both archives
occupied nine cells. The observe run swept nine distinct cells. The baseline
lacked that counter. Live schedules differ even with a common seed. Of 1384
scored windows, 17 crossed both limits at 1.0 with zero resolved windows at
risk. At 0.9 the counts were 40 and one UNSAT. Neither arm improved the
record. A separate 25 s active smoke scored 72 windows with no deferrals.
Keep the controller off by default and reject the 0.9 threshold.
