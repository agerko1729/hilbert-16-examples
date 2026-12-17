"""Finite exterior probes for centered conics with a released reference.

Call check(g) after certifying -1.01 < 10^16000 B_+/A^(m-1) < -.99
for the same input. The dictionary g is built by contours.model().
The standalone entry point also certifies the reference.
All contour signs refer to I/|h|.
"""
from flint import arb, ctx


def _geometry(g):
    L, A, V, m, p, q, d, c, e = [
        g[k] for k in ("L", "A", "V", "m", "p", "q", "d", "c", "s")]
    assert arb(".025") < L < arb(".026") < arb(".9") < A < V < 1
    assert arb("1.01") < p < arb("1.1") and 12 < q < 13 and 735 < m < 736
    assert 0 < c < 1 and 0 < e < 1 and arb(".2") < d < arb(".3")
    assert c/q.sqrt()-d > arb(".001")
    assert e/p.sqrt() > d and g["K"](0) > 0
    xp, xm, X = g["xp"], g["xm"], g["X"]
    assert -V.sqrt() < g["tm"] < xm < 0 < X < xp < g["tp"] < V.sqrt()
    for x, side in ((xp, 1), (xm, -1)):
        y = x + arb(0, "1e-60")
        assert side*g["W"](y) > arb(".01") and side*g["U"](y) > 0
        assert side*g["K"].derivative()(y) < 0
        assert (X < y < g["tp"] if side > 0 else g["tm"] < y < X)
    assert arb("1e-16") < L/20 < L/2 < g["saddle"]
    assert g["saddle"] < arb(".055") < g["cutplus"] < g["Yp"] < arb(".18")
    assert arb(".91") < g["Ym"] < A-arb("1e-61")
    assert arb(".72")*arb("1.03") < m*A/(m+1)
    assert arb(".72") < A*(g["h0"]*arb(-32).exp())**(1/m)
    assert arb("-1.292").exp() < g["cutneg"] < g["cent"]
    # Uniform gaps in f = log(t) for the exterior return bounds.
    gap = arb("1e-8")
    assert (g["mxpos"].log()-3)/m > gap
    assert (2*g["saddle"]/L).log() > gap
    assert (arb(".055")/g["saddle"]).log() > gap
    assert (arb(".72")/g["cutplus"]).log() > gap
    assert (g["cutneg"].log()+arb("1.292"))/m > gap
    for E, z in ((g["E1"], L), (g["E2"], A)):
        assert not E(m*z/(m+1)).contains(0)
        assert sum(abs(E[k]) for k in range(3)) < arb("1e4")
    # The two error allowances used by middle().
    a = arb(".005")
    assert arb("1e5")*(a/arb(".055"))**(m/2)/(a*(m/2-1)) < arb("1e-140")
    assert (arb(".72")/g["Ym"])**m < arb("1e-65")
    assert m*arb("1e-65")/g["Ym"] < arb("1e-61")
    assert 2*arb("1e4")*arb("1e-61")/g["Ym"]**2 < arb("1e-50")


def _tests(g):
    _geometry(g)
    A, L, m = g["A"], g["L"], g["m"]
    rho = arb("-1 +/- 0.01")*arb("1e-16000")

    def correction(t):
        return rho*(A/t)**m/A

    lo, hi = arb("1e-28"), arb("1e-16")
    assert arb("1e4500") < -correction(lo) < arb("1e4600")
    assert abs(correction(hi)) < arb("1e-4200")

    probes = ((lo, -1, 1), (hi, 1, -1), (L/20, 1, 1), (L/2, -1, -1))
    for k, (t, sp, sn) in enumerate(probes):
        # Upper side. The order is the central and then the annular circuit.
        pos, neg = g["low"](t)
        if k == 0:
            assert abs(pos) < arb("1e30") and abs(neg) < arb("1e30")
        corr = correction(t)
        pos, neg = pos+corr, neg-corr
        if k == 1:
            assert -arb("8e15") < neg < -arb("4e15")
        assert sp*pos > 8000 and sn*neg > 8000, (t, pos, neg)
        print("Upper low", t.str(6), pos.str(6, more=True),
              neg.str(6, more=True), flush=True)

    for u, sign in ((".055", -1), (".18", 1), (".72", -1)):
        t = arb(u)
        for i in (1, -1):
            # Lower side. S_m(x_m,0)-S_p(x_p,0) equals B_+.
            val = g["middle"](t, i)-i*correction(t)
            assert sign*val > arb("1e-4"), (u, i, val)
            print("Lower middle", u, i, val.str(6), flush=True)

    # late() integrates directly without subtracting the reference.
    for i, probes in ((1, (-32, -22, -9, -3, 3)),
                      (-1, (-32, -22, -9, -4, -2, "-1.292"))):
        for k, j in enumerate(probes):
            val, full = g["late"](j, i)
            assert (-1)**k * val > arb("1e-16"), (j, i, val)
            print("Lower late", j, i, val.str(6), flush=True)
            if i < 0 and j in (-2, "-1.292"):
                assert (-1)**k * full > arb("1e-16"), (j, full)
                print("Upper full", j, (-full).str(6), flush=True)


def check(g):
    """Check fixed probes using the separately certified reference interval."""
    if not __debug__:
        raise RuntimeError("The certificate requires assertions to be enabled")
    with ctx.workprec(240):
        _tests(g)


if __name__ == "__main__":
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from calibration import geometry, calibration
    from contours import model
    from inputs import inputs

    if not __debug__:
        raise SystemExit("Run without -O so the certificate checks are enabled")
    p, q, d, c, e, m, a, _ = inputs(*sys.argv[1:])
    ctx.dps = 19000
    row = calibration(geometry(p, q, d, c, e), arb(m))
    ref = sum(v*arb(b) for v, b in zip(row, a))
    assert arb("-1.01e-16000") < ref < arb("-.99e-16000")
    print("Normalized upper reference", ref.str(14), flush=True)
    ctx.prec = 240
    from chords import tangency
    h = geometry(p, q, d, c, e)
    om = list(map(arb, a))
    X = tangency(model(h, arb(m), om, arb(".0045")))
    check(model(h, arb(m), om, X))
