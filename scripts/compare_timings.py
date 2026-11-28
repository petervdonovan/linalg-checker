# /// script
# requires-python = ">=3.10"
# dependencies = ["plotly>=6,<7"]
# ///
"""Compare two timing CSVs with grouped bars on a logarithmic millisecond axis."""

import argparse
import csv
import math
import sys
from pathlib import Path

import plotly.graph_objects as go

Case = tuple[str, str]


def read_timings(path: Path, column: str) -> dict[Case, float]:
    timings = {}
    with path.open(encoding="utf-8-sig", newline="") as file:
        rows = csv.DictReader(file)
        for field in ("test_case", column):
            if field not in (rows.fieldnames or []):
                raise ValueError(f"{path}: missing column {field!r}")
        for row in rows:
            name = row.get("test_case")
            if not name:
                raise ValueError(f"{path}:{rows.line_num}: missing test case")
            case = (name, row.get("max_dimension") or "0")
            if case in timings:
                raise ValueError(f"{path}:{rows.line_num}: duplicate case {case!r}")
            try:
                milliseconds = float(row[column])
            except (TypeError, ValueError):
                raise ValueError(
                    f"{path}:{rows.line_num}: invalid {column} value {row[column]!r}"
                ) from None
            if not math.isfinite(milliseconds) or milliseconds < 0:
                raise ValueError(
                    f"{path}:{rows.line_num}: {column} must be finite and nonnegative"
                )
            timings[case] = milliseconds
    return timings


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("older", type=Path, help="older timing CSV")
    parser.add_argument("newer", type=Path, help="newer timing CSV")
    parser.add_argument(
        "--column", default="total_ms", help="millisecond column (default: total_ms)"
    )
    parser.add_argument("--output", type=Path, help="write HTML instead of opening a browser")
    args = parser.parse_args()

    try:
        older = read_timings(args.older, args.column)
        newer = read_timings(args.newer, args.column)
    except (OSError, ValueError, csv.Error) as error:
        parser.error(str(error))

    cases = sorted(older, key=older.__getitem__, reverse=True)
    cases.extend(case for case in newer if case not in older)
    if not any(value > 0 for run in (older, newer) for value in run.values()):
        parser.error("the selected column has no positive timings to plot")

    positions = list(range(len(cases)))
    labels = [
        name if dimension == "0" else f"{name} (dimension {dimension})"
        for name, dimension in cases
    ]
    chart = go.Figure()
    summaries = []
    for label, path, run in (("Older", args.older, older), ("Newer", args.newer, newer)):
        total_seconds = sum(run.values()) / 1000
        over_one_second = sum(value > 1000 for value in run.values())
        summary = (
            f"{total_seconds:.3f} s total, "
            f"examples over 1 s: {over_one_second}"
        )
        print(f"{label} ({path.name}): {summary}")
        summaries.append(f"{label}: {summary}")
        zeros = sum(value == 0 for value in run.values())
        if zeros:
            print(f"{path}: {zeros} zero timings omitted from the log axis", file=sys.stderr)
        chart.add_bar(
            name=f"{label} · {path.name}",
            x=positions,
            y=[run.get(case) or None for case in cases],
            customdata=labels,
            hovertemplate="%{customdata}<br>%{y:.5g} ms",
        )
    chart.update_layout(
        title=dict(
            text=f"Timing comparison · {args.column}",
            subtitle=dict(text="<br>".join(summaries)),
            automargin=True,
        ),
        barmode="group",
        xaxis=dict(tickmode="array", tickvals=positions, ticktext=labels, tickangle=-90),
        yaxis=dict(title="Time (ms)", type="log"),
    )
    if args.output:
        chart.write_html(args.output)
    else:
        chart.show(renderer="browser")


if __name__ == "__main__":
    main()
