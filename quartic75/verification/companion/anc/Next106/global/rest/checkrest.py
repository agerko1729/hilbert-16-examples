"""Quantitative exterior period checks for the fixed rational data.

Run python -I -B checkrest.py. Use --reuse-reference only if the
Paper75 19,000-digit reference enclosure is already available.
Preceding uniform checks are in After75/negative and Paper75/arxiv/anc.
"""

import argparse
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("The comparison checks need assertions.")
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "After75/negative"))
import peaks
import low
import saddle
import late_slope as late
import low_slope
from flint import arb as R, ctx


def local(g):
    p, q, m, A, e, c = (g[k] for k in ("p", "q", "m", "A", "s", "c"))
    W0 = (1-m*A/(m+1)).sqrt()
    box = R(0, "4e-15")
    tests = [
        ("right contact", g["U"](g["tp"]), g["W"](g["tp"]), -1, 1),
        ("left contact", g["U"](g["tm"]), g["W"](g["tm"]), -1, -1),
        ("positive peak", R(0), W0, -1, 0),
        ("negative peak", R(0), -W0, 1, 0),
    ]
    for label, a, b, sign, normal in tests:
        u, w = a+box, b+box
        Q, K, L, N = peaks.density(g, u, w)
        assert Q > R(".1") and -K > R(".0001")
        assert sign*N > R("1e-8")
        curl = N/(Q*K)**2
        assert sign*curl > R("1e-5")
        fu, fw = -2*u*(1/Q+p/(m*K)), -2*w*(1/Q+q/(m*K))
        assert abs(fu)+abs(fw) < 100
        if normal:
            assert normal*(-e*fu+c*fw) > R(".01")
        else:
            uu = -2/Q-4*u*u/Q**2-(2*p/K+4*p*p*u*u/K**2)/m
            ww = -2/Q-4*w*w/Q**2-(2*q/K+4*q*q*w*w/K**2)/m
            uw = -4*u*w*(1/Q**2+p*q/(m*K**2))
            assert uu+abs(uw) < -1 and ww+abs(uw) < -1
            assert abs(L) > R(".001")
        print(label, "density over box", curl.str(7, more=True))

    def t(j):
        return A*(g["h0"]*R(j).exp())**(1/m)

    center = R(late.FULL[0])
    cutl, peak = g["cutneg"].log(), g["cent"].log()
    cutr = m*(g["cutplus"]/A).log()-g["h0"].log()
    assert g["saddle"] < R(".05") < g["cutplus"] < t(-2)
    assert cutr < -2 < center-R("1e-17")
    assert center+R("1e-17") < R("-1.292") < cutl
    assert g["saddle"] < t(-35) and t(cutl) < t(peak) < 1
    near = g["saddle"]*(-R("1e-40")).exp()
    assert near**m > R("1e-1201") and near/(R(13)**(1/m)) > R(".02")
    assert t(-2)**m > R("1e-40")
    assert (peak-cutl)/m > R("1e-4")
    assert (cutl-center-R("1e-17"))/m > R("1e-6")
    assert (R(".09")**m/12000-10000*R(".04")**m/R(".02")**2) > R(".05")**m
    print("Log-height gaps from right and left contacts to peak",
          ((peak-cutr)/m).str(10), ((peak-cutl)/m).str(10))


def annular(g):
    boxes = [row for row in low_slope.low_tests if row[0] == -1]
    assert len(boxes) == 3
    for _, left, right, orientation in boxes:
        l, r = R(left), R(right)
        d = (r-l)/10000
        ll, rr = l+d, r-d
        assert l**g["m"] > R("1e-18000") and r < g["saddle"]*R(".99")
        assert (ll/l).log() > R("1e-30") and (r/rr).log() > R("1e-30")
        for t, s in [(ll, -orientation), (rr, orientation)]:
            value = g["low"](t)[1]-low_slope.reference(g,t)
            assert s*value > 1
        slope = (low_slope.inner_slope(g, -1, l, r)
                 + low_slope.ring_slope(g, l, r)/l.union(r))
        assert orientation*slope > 1000
        print("Annular core in t", ll.str(12), rr.str(12))


def whole(g):
    center = R(late.FULL[0])
    def parameters(width):
        return [late.geometry(g, -1, center+s*R(width)) for s in (-1, 1)]
    pars = [a.union(b) for a,b in zip(*parameters("1e-17"))]
    slope = late.integral(g, -1, pars, full=True, derivative=True, tol="1e-24")
    assert R("6e-8") < slope < R("7e-8")
    maj = late.integral(g, -1, pars, tol="1e-20")
    assert maj < R("-5e-11")
    for side, param in zip((1,-1),parameters("9e-18")):
        v = late.integral(g, -1, param, full=True, tol="1e-45")
        assert R("1e-25") < side*v < R("1e-23")
        print("Full lower at core endpoint", v.str(12))
    print("Full lower I'(h) and divided lower major I/H on original box",
          slope.str(12), maj.str(10, more=True))

    # Evaluate the lower full oval at the exact left wall contact.
    # A wall inversion at tangency would be singular, and is not needed.
    m, A, q = (g[k] for k in ("m","A","q"))
    rel = g["h0"]*g["cutneg"]
    crest = A*m/(m+1)
    fun = lambda z: q*(A-z)-rel*(A/z)**m
    l, r = late._root(fun, g["L"], crest), late._root(fun, crest, A)
    param = (rel,l,r,None,None)
    v = late.integral(g,-1,param,full=True,tol="1e-27")
    assert v < R("-2e-10")
    print("Full lower I/H at left contact",v.str(12))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse-reference", action="store_true")
    opt = parser.parse_args()
    g = peaks.get()
    if not opt.reuse_reference:
        with ctx.workprec(ctx.prec):
            peaks.check.reference()
    peaks.full(g)
    peaks.minor_plus(g)
    peaks.minor_minus_high(g)
    peaks.minor_minus_low(g)
    saddle.geometry(g)
    saddle.annulus(g)
    saddle.lower_major(g)
    low.low(g)
    local(g)
    annular(g)
    with ctx.workprec(450):
        whole(g)
    print("Exterior sign, slope, contact and peak checks passed.")


if __name__ == "__main__":
    main()
