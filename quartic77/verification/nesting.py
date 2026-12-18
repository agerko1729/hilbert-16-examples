"""Certify the order of the m=2789 launch energies, using real balls.

The single crossings and disjointness needed to infer disk inclusion from
this order are proved in the paper. This script does not assume alternation
of stability and does not simulate any trajectory.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv
import sys

from flint import arb, ctx

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from params import parameters


def check():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    ctx.dps = 500
    g, xi, _, _ = parameters()
    _, A, V, d, c, e, p, q, _, _ = g
    m = 2789
    cutK = 1-p*(c*xi+e*d)**2-q*(e*xi-c*d)**2
    contact = (V-xi**2).log()+cutK.log()/m
    saddle = (m*(1-1/p)/(m+1)).log()+((p-1)/(m+1)).log()/m
    assert abs(xi) < arb(".005") and contact < arb("-.08")
    assert (arb(".96").log()+arb(".56").log()/m) > arb("-.05")
    lam = arb(1)/10**16

    def energy(coord, s):
        x = Fraction(s)
        b = arb(x.numerator)/x.denominator
        if coord == 't': return b.log()
        if coord == 'j': return A.log()+(b+(q*A/m).log())/m
        if coord == 'v/sqrt(lambda)': return contact-lam*b*b
        if coord == 'v/lambda': return contact-lam**2*b*b
        if coord == 'u/lambda': return contact+lam**2*b*b
        raise ValueError(coord)

    expected = {
        "UC": ["central_divided"]*21 + ["central_whole"]*20,
        "LC": ["central_divided"]*21,
        "UB": ["annular"]*3 + ["peak_whole"],
        "LB": ["annular"]*3 + ["peak_divided"]*8,
    }
    patterns = {"UC":"AR"*20+"A", "LC":"RA"*10+"R", "UB":"RARA", "LB":"ARA"+"AR"*4}
    with (here / "integer77.csv").open(encoding="ascii", newline="") as f:
        rows = list(csv.DictReader(f))
    assert Counter(r["stability"] for r in rows) == {"attracting":39, "repelling":38}
    for tag, families in expected.items():
        nest = [r for r in rows if r["id"].startswith(tag)]
        assert [r["family"] for r in nest] == families
        assert "".join(r["stability"][0].upper() for r in nest) == patterns[tag]
        prev = None
        for i, row in enumerate(nest, 1):
            assert row["id"] == f"{tag}{i:02d}"
            assert int(row["sign_Z"]) == (1 if tag[0]=="U" else -1)
            lo, hi = (energy(row["coordinate"],row[k]) for k in ("lo","hi"))
            if hi < lo: lo,hi = hi,lo
            assert lo < hi
            if prev is not None: assert lo-prev > arb("5e-35")
            prev = hi
            if tag[1]=="C":
                if row["family"]=="central_divided": assert hi < contact
                else: assert contact < lo and hi < contact + arb("1e-30")
            elif row["family"]=="annular": assert hi < saddle
            else: assert saddle < lo
        print(f"{tag}: {len(nest)} disjoint brackets in increasing energy order.")
    print("All 73 successive gaps exceed 5e-35. All 77 catalog entries agree.")


if __name__ == "__main__":
    check()
