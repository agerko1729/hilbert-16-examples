"""Short positive arcs for the fixed centered conics. Uses python-flint."""
from flint import arb, acb, ctx


RADIUS = ".003"


def _root(f, df, start):
    """Find midpoint candidates, then verify a root by strict endpoint signs."""
    x = start.mid()
    for _ in range(16):
        y = (x - f(x).mid()/df(x).mid()).mid()
        if y == x:
            break
        x = y
    h = (16*(abs(f(x)).upper()/abs(df(x)).lower()+arb(2)**(-ctx.prec))).upper()
    a, b = f(x-h), f(x+h)
    assert (a < 0 < b) or (b < 0 < a)
    return x + arb(0, h)


def tangency(g):
    """Enclose the central wall maximum at the current precision."""
    Q, K, nu = g["Q"], g["K"], g["nu"]
    rr = Q.derivative()*K + nu*Q*K.derivative()
    x = _root(rr, rr.derivative(), arb(".0045"))
    assert 0 < x < arb(".005") and K(x) > 0 and Q(x) > 0
    return x


def _funcs(g, v, x):
    Q, K, nu = g["Q"], g["K"], g["nu"]
    m, p, q = g["m"], g["p"], g["q"]
    A1, A2, G = g["A1"], g["A2"], g["G"]
    P, T = g["P"], g["T"]
    delta = q-p
    Qc, Kc = Q(x), K(x)
    k0 = Kc*(-m*v*v).exp()
    qp, kp = Q.derivative(), K.derivative()

    def wall(z, analytic):
        y, k = Q(z), K(z)
        return (P(z) - T(z)*(qp(z)/y + nu*kp(z)/k))/(y*k)

    def arc(z, analytic):
        k = k0*(Qc/z).pow(m, analytic=analytic)
        dk = -m*k/z
        u = ((q*(g["A"]-z)+k)/delta).sqrt(analytic=analytic)
        w = -((p*(z-g["L"])-k)/delta).sqrt(analytic=analytic)
        du, dw = (dk-q)/(2*delta*u), (p-dk)/(2*delta*w)
        return (A1(z)*dw - A2(z)*du - z*(A1[2]*w-A2[2]*u)/2 - G*dk)/(z*k)

    return wall, arc


def endpoints(g, v, x=None):
    """Left and right roots of f|wall = f_tangent - v^2, v > 0."""
    v = arb(v)
    if x is None:
        x = tangency(g)
    Q, K, nu = g["Q"], g["K"], g["nu"]
    assert 0 < v < arb(".0101")
    Qc, Kc = Q(x), K(x)
    qp, kp = Q.derivative(), K.derivative()
    def f(t):
        return (Q(t)/Qc).log() + nu*(K(t)/Kc).log() + v*v
    def df(t):
        return qp(t)/Q(t) + nu*kp(t)/K(t)
    scale = ((qp(x)/Qc)**2 - 2*Q[2]/Qc + nu*((kp(x)/Kc)**2-2*K[2]/Kc))/2
    step = v/scale.sqrt()
    a, b = (_root(f,df,x+j*step) for j in (-1,1))
    assert a < x < b and 0 < Q(b) < Q(a)
    assert all(K(z)>0 and g["U"](z)>0 and g["W"](z)<0 for z in (a,b))
    return a,b


def chord(g, v):
    """Return an interval for the upper test I_+/h at s = -v^2, 0 < v <= .01."""
    v = arb(v)
    x = tangency(g)
    a, b = endpoints(g,v,x)
    wall, arc = _funcs(g,v,x)
    digs = min(455, max(130, int(-27*float(v.log()/arb(10).log()))+24))
    tol = arb(10)**(-digs)
    f = acb.integral(wall,a,b,rel_tol=tol,abs_tol=tol)
    h = acb.integral(arc,g["Q"](b),g["Q"](a),rel_tol=tol,abs_tol=tol)
    assert f.is_finite() and h.is_finite()
    return (f+h).real


def circle(g, radius=RADIUS):
    """Bound |C(-v^2)| on the specified disk, verifying holomorphic branches."""
    r = arb(radius)
    x = tangency(g)
    Q, K, nu = g["Q"], g["K"], g["nu"]
    def disc(t):
        b = arb(0,t.upper())
        return acb(b,b)
    z = x+disc(2*r)
    qc, kc = Q(z), K(z)
    assert qc.real>0 and kc.real>0
    # The divided difference (f(x)-f(w))/(w-x)^2 is an average of -f''/2.
    bound = ((Q.derivative()(z)/qc)**2 - 2*Q[2]/qc
             +nu*((K.derivative()(z)/kc)**2 - 2*K[2]/kc))/2
    assert bound.real > 1
    # Both complex contacts satisfy |w-x| <= r.
    qr = (abs(Q.derivative()(x))+abs(Q[2])*r)*r
    wall, arc = _funcs(g,disc(r),x)
    wall_bound = abs(wall(x+disc(r),True)).upper()
    arc_bound = abs(arc(Q(x)+disc(qr),True)).upper()
    result = (2*r*wall_bound + 2*qr*arc_bound).upper()
    assert result < 1
    return result
