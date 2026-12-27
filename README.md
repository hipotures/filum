# Filum

Pure-Rust sorting network synthesis, optimization, and verification engine powered by the local CDCL SAT solver [`nodus`](../nodus).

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
