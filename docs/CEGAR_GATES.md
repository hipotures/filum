# Layer geometry and neutral probes

Agent Angel test 932d4799-7cff-4791-b030-12490a7af3b3 on a211a91.
Only 3L varies. 4L uses 32 seeds and batches of 16, including 4L depth
compression. Explicit nonzero LNS settings override the respective auto value.
S1 uses the mean summed worker seconds of two reversed passes (72 windows,
5 s cap). S2 uses one pass (8 hard windows). Counts are UNSAT per pass.

| 3L seeds/batch | S1 s | S1 solved | S2 s | S2 solved |
|---|---:|---:|---:|---:|
| 32/16 | 165.247038 | 47 | 92.737499 | 1 |
| 24/12 | 159.544132 | 49 | 90.932260 | 2 |
| 16/16 | 152.519195 | 48 | 92.446925 | 1 |
| 16/24 | 153.829290 | 48 | 91.798231 | 1 |

N20L93D11 split CCD, CPUs 0-13 and 14-15, seed 123456789, 3L, k <= 25,
5 s, two late cones, orbit 4. Totals over two 60 s runs in reverse order.
Archive coverage is per run.

| 3L | wall s | windows | UNSAT | UNSAT/min | timeouts | neutral | sweeps | distinct cells swept |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 24/12 | 120.07 | 727 | 517 | 258.35 | 210 | 206 | 76 | 8, 7 |
| 16/16 | 120.18 | 730 | 535 | 267.10 | 195 | 222 | 70 | 6, 6 |
| 16/24 | 120.10 | 734 | 541 | 270.27 | 193 | 245 | 64 | 6, 7 |

Select 16/24 for live UNSAT throughput and neutral yield. Both 16-seed arms
lose S1 window 39 and S2 window 1 against 24/12 and sweep fewer basins.
The small difference between the two 16-seed arms needs longer replication.
No record was found.

N18L77D12 depth, delta 0, 4L, k <= 27, same CPU/seed/time cap/orbit settings.
Late cones were requested but are inactive in depth mode. At 32/16, extending
the self-dual neutral probe at depth minus six to 1200 ms changed 60 s results
from 0 to 11 neutral jumps, 3/19 to 5/22 distinct cells per total fetches,
and 144 to 139 UNSAT (297 windows each). The original 24/12 gate gave
0 jumps and 4/20 distinct cells per fetches. Occupied and swept cell counts
are local to the current archive, total fetches accumulate across resets.
