# Filum

Filum searches for sorting networks with fewer comparators or fewer parallel layers. It combines evolutionary search with the `nodus` SAT solver and verifies each candidate improvement on all `2^N` binary inputs using two independent implementations.

## Research results

**The fastest three-layer setting closed 270.27 windows per minute on N20L93D11**, up 4.62% from 258.35. Each closure proves that a particular local replacement is impossible. A neutral jump finds another valid network at the same cost. None of the runs below improved a published record.

[Live runs (CSV)](results/research/marathons.csv) · [Fixed benchmarks (CSV)](results/research/benchmarks.csv) · [Round traces and networks (ZIP, 1.3 MiB)](results/research/traces.zip)

### How many counterexamples should the solver see?

Filum starts with a small set of failing inputs, then adds a batch of counterexamples whenever a proposed replacement fails verification. On a Ryzen 9 7950X3D, 14 cores ran SAT and two generated networks. Each setting ran twice for 60 seconds, with the order reversed on the second pass.

| Initial inputs / batch | UNSAT/min ↑ | Timeouts ↓ | Neutral jumps | Archive fetches |
|---|---:|---:|---:|---:|
| 24 / 12 | 258.35 | 210 | 206 | 76 |
| 16 / 16 | 267.10 | 195 | 222 | 70 |
| **16 / 24** | **270.27** | **193** | **245** | 64 |

The new three-layer default is **16 / 24**. It produced 39 more neutral jumps and 12 fewer archive fetches than 24 / 12. On fixed inputs, 24 / 12 solved one more case on each suite (49 vs 48 on S1 and 2 vs 1 on S2). Four-layer windows retain 32 / 16. [Full comparison and settings](docs/CEGAR_GATES.md)

### What changed the search?

| Experiment | Observation | Data |
|---|---|---|
| N18L77D12 depth search | Allowing up to 1,200 ms for a self-dual neutral probe at layer index 6 raised neutral jumps from **0 to 11** and distinct archive cells visited from **3 to 5** in 60 s. UNSAT fell from 144 to 139. | [Matched runs](results/research/marathons.csv) |
| N20L91D12 depth search | A 30-minute attempt to reach 11 layers with at most 92 comparators closed 3,758 of 8,482 windows. **55.69% timed out**. None of 5,660 Knuth suffix variants improved the network. | [Run totals](results/research/marathons.csv) |
| SAT crossover | Bridging a prefix and suffix from different archive cells returned **25 neutral networks in 64 attempts**, versus 40 in 64 same-parent controls. The cross-cell trials used 154.79 worker-seconds versus 131.89. | [Four targets](results/research/discovery.csv) |
| Early abort | Of 413 improvements found within budget, a score threshold of 0.9 would have interrupted **3**, all recovered on retry. At 1.0 it would have interrupted **0**. Another 169 known-solvable attempts timed out even with the full budget. The controller defaults to off. | [444 controls](results/research/sat-controls.csv) · [138 depth controls](results/research/depth-controls.csv) · [Method](docs/EARLY_ABORT.md) |

### Where does solver time go?

Boolean constraint propagation, including watched clauses, took **74.98%** of solver time on S1 groups B and C and **76.91%** on S2. By comparison, a [verification optimization](results/research/history.csv) cut median verification time from 94.18 to 50.71 ms across 72 windows while end-to-end wall time moved from 11.88 to 11.85 s. [Solver timing breakdown](results/research/timing.csv)

How much could choosing a solver profile for every window save? Across 16 profiles, the single best solver (SBS) uses one profile for the whole suite. The virtual best solver (VBS) picks the fastest profile for each case in hindsight.

| Suite | Default | Best fixed profile | Oracle | Potential saving vs fixed |
|---|---:|---:|---:|---:|
| S1 · 72 windows | 165.26 s | 161.19 s | 146.82 s | 8.92% |
| S2 · 8 hard cases | 92.74 s | 91.11 s | 88.92 s | 2.41% |

Times are summed worker-seconds with timeouts charged at the budget. The oracle is an upper bound on this sample. [Profile results](results/research/benchmarks.csv) · [Data guide and reproduction](results/research/README.md)

## Features

- **Exact Verification:** SWAR `2^N` and independent scalar `2^N` zero-one principle verifiers (every record and neutral jump requires both).
- **SAT-LNS & CEGAR Engine:** One-sided monotone comparator encoding, `Dual-Totalizer` cardinality, incremental warm `reduce -> neutral` assumption flips, external Knuth TAOCP 5.3.4 Ex. 16 suffix permutation orbits `{S_π}`, late `L5..end` low-crossing `WireSubset` cones, and reverse-direction `CompressDepth` (`4L -> 3L`, `δ = 0 | +1`).
- **Split-CCD Marathon Loop:** Continuous CCD1 SWAR evolutionary search feeding a 4D MAP-Elites archive + CCD0 parallel SAT-LNS workers, automatic `N20 -> N19` single-wire projection watching, atomic checkpointing, Agent Angel (`.a2/pause`, `.a2/stop`, `.a2/mv-experiment`) control, and native Visualis v1 telemetry.

## Build & Test

Requires sibling repository `../nodus`:

```bash
cargo test --release
cargo build --release --bin filum
```

## CLI Quick Start

```bash
./target/release/filum lns --help
./target/release/filum verify baselines/known_best.json
./target/release/filum audit-baselines --dir baselines
```

See [RESULTS_WAVE2.md](RESULTS_WAVE2.md) for Wave 2 A/B benchmark gates and CCD split measurements.
The [CEGAR benchmarks](docs/CEGAR_GATES.md) cover layer defaults and archive diversity.
The [early-abort guide](docs/EARLY_ABORT.md) covers the optional split-CCD controller,
SAT controls, retry behavior and Visualis metrics.

## License

[CC0 1.0 Universal](LICENSE).
