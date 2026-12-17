"""Check the 75-row catalog against the literal tables in the four slope tests.

Use --write to regenerate cycles.csv. Only Python's standard library is
required. This checks the transcription and the ordering of the brackets.
For the interval proofs of the signs and slopes, run the paper's verifier.
"""

import argparse
import ast
import csv
from decimal import Decimal as D, Inexact, localcontext
import io
from pathlib import Path


HERE = Path(__file__).resolve().parent
REGIONS = {"UC": "upper_central", "LC": "lower_central",
           "UB": "upper_between_conics", "LB": "lower_between_conics"}
STABILITIES = {"UC": "AR"*19, "LC": "RA"*11, "UB": "RARA", "LB": "ARA"+"AR"*4}

# The numerical proof checks j(t=.72)<-85, v(j=3)>.095 and a_*<3e-22.
# These bounds separate consecutive coordinate ranges in increasing F.
RANGES = {"t": (0, "0", ".72"), "j": (1, "-85", "3"),
          "v": (2, "18e-22", ".095"), "v/a_*": (3, "0", "6"),
          "z": (4, "-.999", ".999")}


def literal_tables(anc, part, *names):
    """Read constants without executing the source or importing python-flint."""
    source = (anc / (part + "_slope.py")).read_text(encoding="utf-8")
    result = {}
    for statement in ast.parse(source).body:
        if isinstance(statement, ast.Assign):
            for target in statement.targets:
                if isinstance(target, ast.Name) and target.id in names:
                    assert target.id not in result
                    result[target.id] = ast.literal_eval(statement.value)
    return tuple(result[name] for name in names)


def t16(z):
    for _ in range(4):
        z = 2*z*z-1
    return z


def catalog(anc):
    low, middle = literal_tables(anc, "low", "low_tests", "middle_tests")
    central, major, full = literal_tables(anc, "late", "CENTRAL", "MAJOR", "FULL")
    chords, scaled = literal_tables(anc, "chord", "centers", "scaled")
    uncut, = literal_tables(anc, "full", "CENTERS")
    assert list(map(len, (low, middle, central, major, full, chords, scaled, uncut))) == [
        5, 5, 5, 6, 1, 5, 7, 8]
    rows = {nest: [] for nest in REGIONS}
    previous = {}

    def add(nest, family, coord, lo, hi, sign_hi):
        # Signs are for final minus initial energy in the counterclockwise
        # return. lo and hi are always sorted in the named coordinate.
        reverse = coord in ("v", "v/a_*")
        rank, left, right = RANGES[coord]
        assert D(left) < lo < hi < D(right) and sign_hi in (-1, 1)
        assert previous.get(nest, (-1, 0)) < (rank, -hi if reverse else lo)
        previous[nest] = rank, -lo if reverse else hi
        inward_sign = -sign_hi if reverse else sign_hi
        # Counterclockwise is backward time for K>0 and forward for K<0.
        attracts = inward_sign == (1 if nest.endswith("C") else -1)
        group = rows[nest]
        n = len(group)+1
        group.append(dict(
            id=f"{nest}{n:02}", region=REGIONS[nest], outer_rank=n,
            parent_id=group[-1]["id"] if group else "", family=family,
            stability="attracting" if attracts else "repelling",
            coordinate=coord, lo=format(lo, "f"), hi=format(hi, "f"),
            ccw_sign_lo=-sign_hi, ccw_sign_hi=sign_hi))

    def pair(coord, lo, hi, upper_sign):
        add("UC", "central_clipped", coord, lo, hi, upper_sign)
        add("LC", "central_clipped", coord, lo, hi, -upper_sign)

    # Low probes give the upper I/|h|, middle probes the lower I/|h|.
    # The counterclockwise displacement has the sign of I/h.
    for k, l, r, sign in low:
        if k == 1:
            pair("t", D(l), D(r), sign)
        else:
            assert k == -1
            add("UB", "annular", "t", D(l), D(r), -sign)
            add("LB", "annular", "t", D(l), D(r), sign)
    for k, mid, sign in middle:
        l, r = D(mid)-D("1e-11"), D(mid)+D("1e-11")
        if k == 1:
            pair("t", l, r, -sign)
        else:
            assert k == -1
            add("LB", "peak_clipped", "t", l, r, -sign)

    def late(mid):
        return D(mid)-D("1e-17"), D(mid)+D("1e-17")

    for i, mid in enumerate(central):
        pair("j", *late(mid), -(-1)**i)
    for i, mid in enumerate(major):
        add("LB", "peak_clipped", "j", *late(mid), -(-1)**i)
    # The full-oval check uses the lower peak. A half-turn negates I.
    add("UB", "peak_uncut", "j", *late(full[0]), -1)

    for i, n in enumerate(chords):
        pair("v", D(n-1)*D("1e-100"), D(n+1)*D("1e-100"), -(-1)**i)
    for i, n in enumerate(scaled):
        pair("v/a_*", D(n)/10**5, D(n+1)/10**5, (-1)**i)
    for k in [-n for n in reversed(uncut)] + list(uncut):
        l, r = D(k-100)/10**5, D(k+100)/10**5
        # The uncut displacement has the signs of -T16 at both endpoints.
        a, b = t16(l), t16(r)
        assert (a > 0) != (b > 0) and min(abs(a), abs(b)) > D(".015")
        add("UC", "central_uncut", "z", l, r, 1 if b < 0 else -1)

    for nest, group in rows.items():
        assert "".join(row["stability"][0].upper() for row in group) == STABILITIES[nest]
    result = [row for group in rows.values() for row in group]
    assert len(result) == 75 and sum(row["stability"] == "attracting" for row in result) == 38
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anc", type=Path, default=HERE / "verification/main/anc",
                        help="directory containing the lower-bound slope tests")
    parser.add_argument("--write", action="store_true", help="regenerate cycles.csv")
    args = parser.parse_args()
    with localcontext() as ctx:
        ctx.prec = 130
        ctx.traps[Inexact] = True
        rows = catalog(args.anc)
    buf = io.StringIO()
    writer = csv.DictWriter(buf, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    target = HERE / "cycles.csv"
    if args.write:
        target.write_bytes(buf.getvalue().encode("ascii"))
    if target.read_text(encoding="ascii") != buf.getvalue():
        raise SystemExit("cycles.csv differs from the catalog generated from the slope tables.")
    print("75 ordered brackets checked. There are 38 attracting and 37 repelling cycles.")


if __name__ == "__main__":
    main()
