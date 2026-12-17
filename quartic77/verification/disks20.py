# Adapted from hilbert-16-examples/quartic75/verification/main/anc.
from flint import arb, acb, ctx
from contours20 import root, integral as regular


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
    assert i*g["U"](b) > 0 and not g["U"](a).contains(0)
    if i<0: assert g["U"](a)<0
    assert lo < y < hi and lo < z < hi
    u = -ur(hi,y)-ur(hi,z) if i > 0 else whole-reg(True,y,z)
    if i>0 and g["U"](a)>0: u=reg(True,y,z)
    w = reg(False,y,z)
    if derivative:
        boundary = g["G"]*(1/z-1/y)+H(a)-H(b)
    else:
        boundary = ((z/A)**m*B(b)-(y/A)**m*B(a))/rel+i*(H(a)-H(b))
    return u+w+boundary


def disk_slope(g,i,lo,hi):
    """I'(h) for a lower middle arc. Regular integrals are oriented uphill in Q."""
    A,L,Q,K,H,U,W,delta,p,q,m=[g[k]for k in
                    ('A','L','Q','K','H','U','W','delta','p','q','m')]
    t=lo.union(hi)
    def close(j):
        x,_,w=g["close"](t,j)
        return x,H(x,w,j)
    x_m,Hm=close(3)
    if i==1 and (hi/g["Yp"])**m < arb("1e-30"):
        x,Hx=close(2)
    else:
        l,r=((g["X"],g["xp"])if i==1 else(-g["xr"]+arb("1e-5"),g["tm"]))
        def other(t):
            return root(lambda u:(Q(u)/t)**m*K(u)-i,l,r)
        x=other(lo).union(other(hi))
        assert l<x<r
        Hx=H(x)
    assert U(x_m)<0 and W(x_m)<0 and i*U(x)>0
    assert not W(x).contains(0) and (i==1 or W(x)<0)
    y,z=Q(x_m),Q(x)
    def bottom(t):
        d=(lambda u:p*(u-L))if i==1 else(lambda u:q*(A-u))
        return root(lambda u:d(u)-(t/u)**m,L,t*arb('1.03'))
    a=bottom(lo).union(bottom(hi))
    r=A+arb(0,'1e-61')
    assert (t/y)**m<arb('1e-65') and a<z<y<r
    assert q*(A-r.lower())+i*(t/r.lower())**m>0
    assert q*(A-r.upper())+i*(t/r.upper())**m<0
    tol='1e-21'
    def reg(isu):
        E=g['E2' if isu else 'E1']
        def kernel(v,analytic):
            w=z+(y-z)*v
            d=q*(A-w)if isu else p*(w-L)
            u2=d+(t/w).pow(m,analytic=analytic)
            return E(w)/(w*w*u2.sqrt(analytic=analytic))
        return (y-z)*regular(kernel,0,1,tol)/(2*delta.sqrt())
    edge=i*(g['G']*(1/z-1/y)+Hm-Hx)
    crest=rad(g,True,r,y,tol)
    if i==1:
        return edge-2*crest-reg(True)+rad(g,False,a,y,tol)+(
            1 if W(x)>0 else -1)*rad(g,False,a,z,tol)
    return edge+2*crest+rad(g,True,a,y,tol)+rad(g,True,a,z,tol)-reg(False)
