"""Recompute the solver, geometry and discovery tables from traces.zip on stdout."""

import csv
import io
import sys
from collections import defaultdict
from pathlib import Path
from statistics import mean
from zipfile import ZipFile


def windows(archive, name):
    """Window totals repeat on every CEGAR round. Count each attempt once."""
    with archive.open(name) as stream:
        for row in csv.DictReader(io.TextIOWrapper(stream, encoding="utf-8")):
            if int(row.get("round", 1)) <= 1:
                yield row


def paired(archive, suite, arms, directory):
    """Average capped worker seconds per window across opposite-order S1 passes."""
    keys = {}
    costs = {}
    for arm in arms:
        by_index = defaultdict(list)
        for block in range(2 if suite == "s1" else 1):
            name = f"{directory}/{suite}-{block}-{arm}.csv"
            seen = set()
            for row in windows(archive, name):
                idx = int(row["idx"])
                key = tuple(row[k] for k in "target start span extra sd cpu seed k".split())
                if idx in seen or keys.setdefault(idx, key) != key:
                    raise ValueError(f"Unpaired window {idx} in {name}")
                seen.add(idx)
                cap = 5 if suite == "s1" else (12 if idx < 6 else 15)
                solved = row["status"] != "TIMEOUT"
                cost = min(cap, float(row["wall_ms"]) / 1000) if solved else cap
                by_index[idx].append((cost, solved))
            if seen != set(range(72 if suite == "s1" else 8)):
                raise ValueError(f"Incomplete pass in {name}")
        costs[arm] = [tuple(map(mean, zip(*by_index[i]))) for i in sorted(keys)]
    return costs


def report(archive):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["suite", "experiment", "configuration", "worker_s", "solved"])
    for suite in ("s1", "s2"):
        profiles = paired(archive, suite, range(27), "oracle")
        geometry = paired(archive, suite, ["24x12", "16x16", "16x24", "32x16"], "geometry")

        def emit(group, name, values):
            costs, solved = zip(*values)
            writer.writerow([suite, group, name, f"{sum(costs):.6f}", sum(solved)])

        for arm, values in geometry.items():
            emit("3L", arm, values)
        for arm, values in profiles.items():
            emit("oracle", arm, values)
        for count in (14, 16, 22):
            arms = [profiles[i] for i in range(count)]
            # Choose after averaging passes. Break ties in profile order.
            best = min(range(count), key=lambda i: sum(v[0] for v in arms[i]))
            emit(f"{count} profiles", f"SBS {best}", arms[best])
            emit(f"{count} profiles", "VBS", [min(col, key=lambda v: v[0]) for col in zip(*arms)])


def timing(archive):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    phases = ["bcp", "analysis", "reduce", "inproc", "branch"]
    writer.writerow(["suite", "group", "solve_s", *(p + "_pct" for p in phases), "other_pct"])
    for suite in ("s1", "s2"):
        rows = list(windows(archive, f"probes/timed-{suite}-0-0.csv"))
        for group in (["A", "B", "C", "BC", "ABC"] if suite == "s1" else ["S2"]):
            sample = [r for r in rows if r["group"] in group]
            seconds = sum(float(r["solve_ms"]) for r in sample) / 1000
            shares = [sum(int(r[p + "_ns"]) for r in sample) / 1e7 / seconds for p in phases]
            writer.writerow([suite, group, f"{seconds:.4f}",
                             *(f"{v:.3f}" for v in shares + [100 - sum(shares)])])


def discovery(archive):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["target", "probe", "attempts", "neutral", "unsat", "timeouts", "worker_s"])
    for name in sorted(archive.namelist()):
        if not name.startswith("probes/N") or not name.endswith(".csv"):
            continue
        rows = list(windows(archive, name))
        for kind in sorted({r["kind"] for r in rows}):
            sample = [r for r in rows if r["kind"] == kind]
            counts = [sum(r["status"] == s for r in sample) for s in ("Neutral", "Unsat", "Timeout")]
            if sum(counts) != len(sample):
                raise ValueError(f"Unexpected status for {kind} in {name}")
            seconds = sum(float(r["wall_ms"]) for r in sample) / 1000
            writer.writerow([Path(name).stem, kind, len(sample), *counts, f"{seconds:.6f}"])


if __name__ == "__main__":
    tables = {"benchmarks": report, "timing": timing, "discovery": discovery}
    if len(sys.argv) != 2 or sys.argv[1] not in tables:
        sys.exit("Usage: python3 summarize.py benchmarks|timing|discovery")
    with ZipFile(Path(__file__).with_name("traces.zip")) as traces:
        tables[sys.argv[1]](traces)
