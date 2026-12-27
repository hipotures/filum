# Filum benchmark data

[Main results](../../README.md#research-results) · [Download traces.zip](traces.zip)

These measurements were collected on an AMD Ryzen 9 7950X3D. The profile and
discovery experiments used Filum `a211a91` and nodus `042bb90` with isolated
experimental modifications. Commits `614b029` and `792725b` contain the selected
geometry changes and the optional controller respectively.

## Reading the results

| File | Unit of observation |
|---|---|
| [marathons.csv](marathons.csv) | One 14+2 live run. Blank cells mean the counter was unavailable. The seed and CPU layout were fixed within comparisons, but concurrent scheduling changes the search trajectory. |
| [benchmarks.csv](benchmarks.csv) | One fixed benchmark configuration. Time is summed over workers. S1 averages two opposite-order passes before selecting a winning profile per window. S2 has one pass. Fractional solved counts are pass averages. |
| [timing.csv](timing.csv) | One group of cases in a separately instrumented run. Percentages use summed solver time. BC and ABC are aggregates. Rust wall timers include watch handling in BCP. |
| [discovery.csv](discovery.csv) | One probe type per target. Cross-cell and same-parent bridge trials match CPU, seed, prefix parent, window and budget. Repeated controls can return the same network. |
| [history.csv](history.csv) | One 72-window S1 run per commit and repeat. Wall seconds measure elapsed time. Verification and solve milliseconds are summed across workers. |
| [sat-controls.csv](sat-controls.csv) and [depth-controls.csv](depth-controls.csv) | One constructed SAT attempt. A blank score means the case never reached an eligible third round. Count false aborts among rows with status `Improved`. The two files cover disjoint suites. |

For the three-layer comparison, pool the two `n20-*` runs per setting and
divide total UNSAT by total elapsed minutes. The N18 comparison uses
`n18-control-32x16` and `n18-new-32x16`. The `pair-*` trials used 300 s
each. The observe build used a 16/16 override and did not interrupt solves.
The 30-minute `depth-30min` run used the earlier 24/12 setting on four
layers. The separate `ml-*` runs tested historical profile selection.

See [CEGAR settings](../../docs/CEGAR_GATES.md) and
[positive controls and retries](../../docs/EARLY_ABORT.md) for the exact
comparisons, limitations and commands for generating SAT controls.

## Recompute the fixed-suite summaries

From the repository root, run the [standard-library script](summarize.py)
with Python 3. It reads the ZIP directly and writes CSV to standard output.

```sh
python3 results/research/summarize.py benchmarks
python3 results/research/summarize.py timing
python3 results/research/summarize.py discovery
```

S1 has 72 single-thread windows per pass, each capped at 5 s, with a fixed
window-to-CPU assignment across 16 cores. S2 has six 12 s windows and two
15 s synthesis cases on eight cores. A timeout is charged at the cap and
remains unresolved. Fixed-suite timings and live throughput have different
denominators.

## Archive contents

All entries are CSV or text. Each trace with a `round` column repeats
window-level totals on every round. Use just the first row per attempt
(round 1, or 0 for immediate results) for totals. Round-level conflict
counts are deltas. Times are milliseconds unless a column specifies a unit.

| Directory | Contents |
|---|---|
| `oracle/` | 4,104 attempts in files named `suite-pass-arm.csv`. Arms 0–15 are solver profiles, with 0 the default. Arms 16–21 test polarity, disabled or light inprocessing, focused or stable restarts, and fixed clause tiers. Arms 22–26 vary seeds, batch or both. |
| `geometry/` | Fixed-suite windows by pass and three-layer seed/batch setting. Four-layer windows retain 32/16. |
| `probes/` | Timed solver phases, plain comparisons and four target-specific traces. Plain arms 0, 28, 29, 30 and 31 cover default, lazy XOR allocation, 16 seeds for three layers, delayed reductions and the three-layer setting with profile 1. |
| `networks/` | Comparator lists for sampled basins and candidate networks. Parent indices `a` and `b` in the corresponding probe CSV refer to basin IDs. The coverage table counts distinct networks after canonicalization. |
| `live/` | Progress samples and final counters keyed by the run names in marathons.csv. |
| `history/` | Per-window CSVs and run summaries for the three historical revisions. |
| `replay/` | Offline simulation grid with the tested network width excluded from Ridge training. A zero threshold denotes an unconditional cap. Projected rates assume immediate reuse of saved time and exclude retry costs. |
