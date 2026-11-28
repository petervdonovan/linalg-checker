"""Benchmark individual Z3 SAT checks at 1 and 6 threads on the proof corpus."""

import argparse
import csv
import json
import resource
import math
import os
from pathlib import Path
from statistics import median
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SNAPSHOTS = ROOT / "src/natural_deduction/snapshots"
ORDERS = ((1, 6), (6, 1), (1, 6))
PHASES = ("query_ms", "z3_sat_ms", "decode_ms", "total_ms")
ADDRESS_SPACE_LIMIT = 5 * 1024**3
THREADS = ORDERS[0]


def run_benchmarks():
    build = subprocess.run(
        ["cargo", "test", "--lib", "--no-run", "--message-format=json"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    exe = next(
        a["executable"]
        for a in map(json.loads, build.stdout.splitlines())
        if a.get("executable") and "lib" in a["target"]["kind"]
    )
    names = [
        line[2:]
        for line in (SNAPSHOTS / "smt_backend.md").read_text().splitlines()
        if line.startswith("# ")
    ][1:]
    assert names and len(names) == len(set(names))
    cores = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        cores.setdefault(
            tuple(
                (topology / key).read_text().strip()
                for key in ("physical_package_id", "core_id")
            ),
            cpu,
        )
    if len(cores) < 6:
        raise RuntimeError("benchmark requires six available physical cores")
    cpus = list(cores.values())[:6]

    def limits():
        os.sched_setaffinity(0, cpus)
        resource.setrlimit(
            resource.RLIMIT_AS, (ADDRESS_SPACE_LIMIT, ADDRESS_SPACE_LIMIT)
        )
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    for round_number, order in enumerate(ORDERS, 1):
        for threads in order:
            path = timing_path(threads, f"round-{round_number}")
            print(f"Round {round_number}, {threads} thread(s)", flush=True)
            with path.open("w", newline="") as f:
                writer = csv.DictWriter(
                    f,
                    fieldnames=(
                        "test_case",
                        "max_dimension",
                        "threads",
                        "round",
                        "outcome",
                        *PHASES,
                        "cpu_ticks",
                    ),
                    lineterminator="\n",
                )
                writer.writeheader()
                for name in names:
                    env = dict(
                        os.environ,
                        SAT_BENCH_ROUND=str(round_number),
                        SAT_BENCH_THREADS=str(threads),
                        SAT_BENCH_CASE=name,
                        MALLOC_ARENA_MAX="2",
                    )
                    result = subprocess.run(
                        [
                            exe,
                            "proof_report_sat_threads",
                            "--ignored",
                            "--nocapture",
                            "--test-threads=1",
                        ],
                        cwd=ROOT,
                        env=env,
                        preexec_fn=limits,
                        capture_output=True,
                        text=True,
                        timeout=60,
                    )
                    if result.returncode:
                        diagnostic = (result.stderr + result.stdout).lower()
                        if not any(
                            msg in diagnostic
                            for msg in (
                                "out of memory",
                                "out_of_memory",
                                "bad_alloc",
                                "memory allocation",
                                "cannot allocate memory",
                            )
                        ):
                            raise RuntimeError(f"{name}: {diagnostic}")
                        row = dict(
                            test_case=name,
                            max_dimension=0,
                            threads=threads,
                            round=round_number,
                            outcome="MemoryLimit",
                        )
                    else:
                        row = json.loads(
                            result.stdout.split("SAT_BENCH_ROW ", 1)[1].splitlines()[0]
                        )
                    writer.writerow(row)
                    f.flush()


def timing_path(threads, sample):
    return SNAPSHOTS / f"smt_backend.threads-{threads}.{sample}.timing.csv"


def summarize():
    runs = {}
    totals = {}
    medians = {}
    names = None
    for threads in THREADS:
        samples = []
        for round_number in range(1, 4):
            with timing_path(threads, f"round-{round_number}").open(newline="") as f:
                rows = list(csv.DictReader(f))
            current = [row["test_case"] for row in rows]
            if names is None:
                names = current
            if not current or len(set(current)) != len(current) or current != names:
                raise ValueError("expected the same unique named cases in each run")
            for row in rows:
                if (int(row["threads"]), int(row["round"]), row["max_dimension"]) != (
                    threads,
                    round_number,
                    "0",
                ):
                    raise ValueError(f"inconsistent run metadata: {row}")
                if row["outcome"] not in {
                    "SAT",
                    "UNSAT",
                    "Timeout",
                    "Unknown",
                    "InvalidModel",
                    "MemoryLimit",
                }:
                    raise ValueError(f"unexpected outcome: {row}")
                for phase in PHASES:
                    if row["outcome"] == "MemoryLimit" and not row[phase]:
                        row[phase] = math.nan
                        continue
                    value = float(row[phase])
                    if not math.isfinite(value) or value < 0:
                        raise ValueError(f"invalid {phase}: {row}")
                    row[phase] = value
            samples.append(rows)
        runs[threads] = samples
        totals[threads] = [
            {p: sum(row[p] for row in rows) for p in PHASES} for rows in samples
        ]
        medians[threads] = []
        for cases in zip(*samples):
            outcomes = sorted({c["outcome"] for c in cases})
            if "MemoryLimit" in outcomes:
                continue  # no fabricated elapsed time for an aborted invocation
            medians[threads].append(
                dict(
                    test_case=cases[0]["test_case"],
                    max_dimension=0,
                    threads=threads,
                    outcome="/".join(outcomes),
                    **{p: median(c[p] for c in cases) for p in PHASES},
                )
            )
        with timing_path(threads, "median").open("w", newline="") as f:
            writer = csv.DictWriter(
                f,
                fieldnames=(
                    "test_case",
                    "max_dimension",
                    "threads",
                    "outcome",
                    *PHASES,
                ),
                lineterminator="\n",
            )
            writer.writeheader()
            writer.writerows(medians[threads])

    # Compare suite wall times within each round; summing per-case medians
    # would combine measurements from different processes.
    eligible = [1]
    for threads in THREADS:
        print(f"\n{threads} thread(s)")
        for r, sample in enumerate(runs[threads]):
            counts = {
                s: sum(row["outcome"] == s for row in sample)
                for s in sorted({row["outcome"] for row in sample})
            }
            print(
                f"round {r+1}: {counts}, "
                + ", ".join(f"{p}={totals[threads][r][p]/1000:.3f}s" for p in PHASES)
            )
        tick_hz = os.sysconf("SC_CLK_TCK")
        sampled_cores = [
            int(r["cpu_ticks"]) * 1000 / (tick_hz * r["total_ms"])
            for run in runs[threads]
            for r in run
            if r["cpu_ticks"]
        ]
        if sampled_cores:
            print(
                "CPU-seconds per wall second on the existential case:",
                ", ".join(f"{value:.2f}" for value in sampled_cores),
            )
        if threads == 1:
            continue
        for phase in ("z3_sat_ms", "total_ms"):
            baseline = median(run[phase] for run in totals[1])
            current = median(run[phase] for run in totals[threads])
            print(f"{phase} median aggregate speedup: {baseline/current:.3f}x")
        issues = [
            (r + 1, c["test_case"], b["outcome"], c["outcome"])
            for r, (base, candidate) in enumerate(zip(runs[1], runs[threads]))
            for b, c in zip(base, candidate)
            if c["outcome"] not in {"SAT", "UNSAT"}
            or (b["outcome"] in {"SAT", "UNSAT"} and c["outcome"] != b["outcome"])
        ]
        if issues:
            print("qualification failures:", issues)
        if not issues and all(
            c["total_ms"] < b["total_ms"] for b, c in zip(totals[1], totals[threads])
        ):
            eligible.append(threads)
        base_ms = {r["test_case"]: r["z3_sat_ms"] for r in medians[1]}
        changes = sorted(
            (c["z3_sat_ms"] - base_ms[c["test_case"]], c["test_case"])
            for c in medians[threads]
            if c["test_case"] in base_ms
        )
        print("largest median solve deltas (ms):", changes[:3], changes[-3:][::-1])
    winner = min(eligible, key=lambda t: median(s["total_ms"] for s in totals[t]))
    print(f"\nSelected production thread count: {winner}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--summarize-only",
        action="store_true",
        help="regenerate median CSVs from the six existing runs",
    )
    if not parser.parse_args().summarize_only:
        run_benchmarks()
    summarize()
