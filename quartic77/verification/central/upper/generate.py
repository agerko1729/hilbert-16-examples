"""Reconstruct and compare the proposals in Quartic77.Upper.Chord."""

import argparse
import csv
from pathlib import Path

import arcs
import render

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parents[2] / "formal" / "lean" / "Quartic77" / "Upper" / "Chord"


def generate(output, index):
    checked = 0

    def write(name, text):
        nonlocal checked
        rel = (name[3:] if name.startswith("../") else "Cells/" + name) + ".lean"
        text = text.rstrip() + "\n"
        if output is not None:
            dest = output / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("x", encoding="utf-8", newline="\n") as f:
                f.write(text)
        if text != (REFERENCE / rel).read_text(encoding="utf-8"):
            raise ValueError("Proposal differs from " + rel)
        checked += 1

    with (HERE / "grid.csv").open() as f:
        rows = list(csv.reader(f))[1:]
    if index is not None and not 0 <= index < len(rows):
        raise ValueError("Invalid zero-based index")
    sectors, switches = [], []
    for i, row in enumerate(rows):
        if index is not None and i != index:
            continue
        data = arcs.reproduce(row)
        render.emit(data, write)
        render.anchor(data, write)
        switch = render.pocket(data)
        tests = render.bounds(data, switch)
        render.output(data, tests, write)
        sectors.append([int(row[0]), int(row[1]), tests])
        if switch:
            switches.append(switch)
        print(f"Checked interval {i} with {len(data[5])} panels", flush=True)
    if index is None:
        render.wide(write)
        render.merge(sectors, switches, write)
        render.tail(sectors[-1][1], write)
    print(f"Compared {checked} Lean sources", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write copies to an empty directory")
    parser.add_argument("--index", type=int, help="Check a single interval, numbered 0 through 45")
    args = parser.parse_args()
    generate(args.output, args.index)
