"""High-level exterior test values and h-derivatives, in interval arithmetic.
See late_slope.tex. Run as python -I -B late_slope.py.
"""
from flint import arb, acb, ctx


def _data(g, isu):
    if isu:
        return -g["q"], g["A"], g["E2"]
    return g["p"], g["L"], g["E1"]


def _interval(fn, tol):
    val = acb.integral(fn, 0, 1, rel_tol=arb(tol), abs_tol=arb(tol))
    assert val.is_finite() and val.imag.contains(0)
    return val.real


def _anchored(g, isu, r, b, tol, rel=None):
    """Remove a square-root endpoint at r using z = r+(b-r)v^2.

    rel=None gives the unsigned-direction h derivative of the primitive
    (taking the plus sign for either type of radical). Otherwise gives the
    primitive difference divided by |h|, where rel = |h|/A^m.
    """
    m, delta = g["m"], g["delta"]
    slope, zero, E = _data(g, isu)
    assert b > r > 0 or r > b > 0
    k = b-r
    ratio = k/r
    def kernel(v, analytic):
        w = ratio*v**2
        z = r*(1+w)
        if abs(w) < arb("0.001"):
            div = m*(-w).hypgeom_2f1(1, m+1, 2)
        else:
            div = (1-(1+w).pow(-m, analytic=analytic))/w
        f = (slope*(k+(r-zero)*ratio*div)).sqrt(analytic=analytic)
        if rel is None:
            return E(z)/(z*z*f)
        t = (z/g["A"]).pow(m, analytic=analytic)
        return 2*t*E(z)*v*v*f/(rel*z*z)
    return abs(k)*_interval(kernel, tol)/delta.sqrt()


def rad(g, isu, r, b, tol="1e-26"):
    """Integral from min(r,b) to max(r,b) of E/(2z^2 sqrt(delta R)).
    R(z) = d(z)-d(r)(r/z)^m, where d(z) is q(A-z) for isu=True and
    p(z-L) otherwise. E is E2 for isu=True and E1 otherwise.
    """
    return _anchored(g, isu, r, b, tol)


def _root(fn, left, right):
    left, right = arb(left).mid(), arb(right).mid()
    sign = 1 if fn(right) > 0 else -1
    assert left < right and sign*fn(left) < 0 < sign*fn(right)
    for _ in range(ctx.prec-40):
        mid = ((right+left)/2).mid()
        v = sign*fn(mid)
        if v > 0:
            right = mid
        elif v < 0:
            left = mid
        else:
            break
    return left.union(right)


def geometry(g, i, j):
    """End parameters on the wall, and turning points of Q at U=0."""
    assert i in [1, -1]
    A, m, q = g["A"], g["m"], g["q"]
    rel = g["h0"]*arb(j).exp()
    wall = lambda x: (g["Q"](x)/A)**m*g["K"](x)-i*rel
    u2 = lambda v: q*(A-v)+i*rel*(A/v)**m
    if i > 0:
        l, t, r = g["xm"], g["X"], g["xp"]
        lo = arb(0)  # No lower U=0 turn.
        hi = _root(u2, A, 1)
    else:
        l, t, r = -g["xr"]+arb("1e-7"), g["tm"], g["xm"]
        crit = m*A/(m+1)
        lo = _root(u2, g["L"], crit)
        hi = _root(u2, crit, A)
        assert g["L"] < lo < crit < hi < A
    a = _root(wall, l, t)
    b = _root(wall, t, r)
    assert l < a < t < b < r
    return rel, lo, hi, a, b


def integral(g, i, pars, full=False, derivative=False, tol="1e-60"):
    """I/|h|, or I'(h) for derivative=True. Uses lower orientation."""
    rel, lo, hi, a, b = pars
    A,m,delta,Q,B,H = [g[k] for k in ("A","m","delta","Q","B","H")]
    def ur(r,c):
        return _anchored(g, True, r, c, tol, None if derivative else rel)
    def reg(isu,l,r):
        slope,zero,E = _data(g,isu)
        k = 1 if isu else -1
        def kernel(s,analytic):
            z = l+(r-l)*s
            v = (z/A).pow(m,analytic=analytic)/rel
            f = (slope*(z-zero)+k*i/v).sqrt(analytic=analytic)
            wt = k/(2*f) if derivative else v*f
            return E(z)*wt/(z*z)
        return (r-l)*_interval(kernel,tol)/delta.sqrt()
    whole = arb(0)
    if i < 0:
        mid = (lo+hi)/2
        whole = 2*(ur(lo,mid)+ur(hi,mid))
    if full:
        assert i < 0
        return whole
    y,z = Q(a),Q(b)
    assert g["W"](a) < 0 and g["W"](b) < 0
    assert g["U"](a) < 0 and i*g["U"](b) > 0
    assert lo < y < hi and lo < z < hi
    u = -ur(hi,y)-ur(hi,z) if i > 0 else whole-reg(True,y,z)
    w = reg(False,y,z)
    if derivative:
        boundary = g["G"]*(1/z-1/y)+H(a)-H(b)
    else:
        boundary = ((z/A)**m*B(b)-(y/A)**m*B(a))/rel+i*(H(a)-H(b))
    return u+w+boundary


CENTRAL = ("-70.75121607108002293", "-26.85428891877860788",
           "-11.30374217221328449", "-4.39018633382740870",
           "2.37358024111391233")
MAJOR = ("-75.70627064038781675", "-29.93241527904676026",
         "-13.28538683087913432", "-5.88916958413717102",
         "-2.51829202018896993", "-1.29645157246499150")
FULL = ("-1.29522955479054395",)


def check(g):
    """Check 12 intervals. Symmetry duplicates the five central intervals."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with ctx.workprec(450):
        j0 = g["m"]*(arb("0.72")/g["A"]).log()-g["h0"].log()
        assert j0 < -85 and g["saddle"] < g["cutplus"] < arb(".72")
        assert g["mxpos"].log() > 3 and g["cutneg"].log() > arb("-1.292")
        cases = ((1, False, CENTRAL, (j0,-32,-22,-9,-3,3)),
                 (-1, False, MAJOR, (j0,-32,-22,-9,-4,-2,"-1.292")),
                 (-1, True, FULL, (-2,"-1.292")))
        assert (len(CENTRAL),len(MAJOR),len(FULL)) == (5,6,1)
        for i, full, centers, old in cases:
            assert len(old) == len(centers)+1
            for k, center in enumerate(centers):
                bounds = [arb(center)+s*arb("1e-17") for s in (-1,1)]
                assert arb(old[k]) < bounds[0] < bounds[1] < arb(old[k+1])
                boxes = [geometry(g,i,v) for v in bounds]
                values = [integral(g,i,p,full,tol="1e-83") for p in boxes]
                orient = -1 if full or k%2 else 1
                assert -orient*values[0] > arb("1e-32")
                assert orient*values[1] > arb("1e-32")
                params = [a.union(b) for a,b in zip(*boxes)]
                slope = integral(g,i,params,full,True,tol="1e-24")
                assert i*orient*slope > arb("4e-15")
                name = "Central" if i>0 else ("Lower full" if full else "Major")
                print(name, center, "I'(h)", slope.str(7), flush=True)
        print("17 high-level exterior slope brackets passed.", flush=True)


if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from check import get
    check(get()[1])
