"""Ordinary periods at a finite-exponent two-conic tangency.

All inequalities are strict Arb interval comparisons. See inner.tex
for the analytic-contour argument and the bounds used by the quadrature.
"""
from pathlib import Path
import sys

from flint import acb, acb_series, arb, arb_mat, ctx


def tangent(g, nu):
    _, _, V, d, c, e, p, q, xp, xm = g

    def wall(x):
        U, W = c*x + e*d, e*x - c*d
        Q, K = V - x*x, 1 - p*U*U - q*W*W
        Kx = -2*(p*c*U + q*e*W)
        fx = -2*x/Q + nu*Kx/K
        fxx = -2/Q - 4*x*x/Q**2 - nu*(2*(p*c*c + q*e*e)/K + (Kx/K)**2)
        return fx, fxx, Q.log() + nu*K.log()

    x = arb(0)
    for _ in range(8):
        fx, fxx, _ = wall(x)
        x = (x - fx/fxx).mid()
    assert xm < x < xp and V < 1
    # On the middle interval f_xx < -2, hence this encloses the critical point.
    x += arb(0, (abs(wall(x)[0])/2).upper())
    return wall(x)[2]


def guess(J, f, nu):
    z = acb('0.0665')
    for _ in range(9):
        Q, K = 1 - z, 1 - J*z
        z = (z + (Q.log() + nu*K.log() - f)/(1/Q + nu*J/K)).mid()
    assert abs(z - arb('0.0665')) < arb('0.0036')
    return z


def residual(z, J, f, nu):
    # The fixed-point contraction has constant strictly less than 1/2.
    return 2*abs(1 - (f - nu*(1-J*z).log()).exp() - z)


def domain(g, omega, nu, f):
    _, _, V, d, c, e, p, q, _, _ = g
    H = arb('.30')
    radius = arb('1e-5')
    bound = q + (q-p)*H.sinh()**2
    assert 0 < nu < arb('.0014') and 0 < p < q < 13
    assert 0 < c < 1 and 0 < e < 1 and arb('.25') < d < 1
    assert all(abs(x) < 6 for x in omega)
    assert bound < 14 and 1 - arb('.0701')*bound > arb('.04')
    # |log K + 1.25| < 2.54 on the z-disc.
    assert max(abs(arb('.04').log() + arb('1.25')),
               abs(arb(2).log() + arb('1.25')))**2 + (arb.pi()/2)**2 < arb('2.54')**2
    anchor = (f + nu*arb('1.25')).exp()
    shift = abs(1 - anchor - arb('.0665'))
    assert shift + anchor*((radius + nu*arb('2.54')).exp()-1) < arb('.0036')
    assert nu*bound/arb('.04') < arb('.5')

    # The lower and upper edges of the displaced strip each have the
    # same zero count as d*(1+sin(theta-alpha)), also on the conjugate edge.
    alpha = (e/c).atan()
    n = 2048
    delta = arb.pi()/n
    ff = acb(f + arb(0, radius), arb(0, radius))
    for h in (arb('.08'), H):
        for i in range(n):
            x = (2*i + 1)*delta + arb(0, delta.upper())
            t = acb(x, h)
            J = p + (q-p)*t.sin()**2
            z = guess(J.mid(), f.mid(), nu.mid())
            gap = (abs(z-d*d) + residual(z, J, ff, nu))*2*h.cosh()
            assert d*(h.cosh() + (x-alpha).sin()) - gap > arb('1e-4')


def profile(J, f, nu, depth):
    z = guess(J, f, nu)
    err = arb(0, residual(z, J, f, nu).upper())
    z += acb(err, err)
    # (a-bz) z_f = -(1-z)(1-Jz)
    a, b = 1 + nu*J, (1+nu)*J
    w = [z, -(1-z)*(1-J*z)/(a-b*z)]
    for k in range(1, depth):
        h = (1+J)*w[k] - J*sum(w[i]*w[k-i] for i in range(k+1))
        h += b*sum(w[i]*(k+1-i)*w[k+1-i] for i in range(1, k+1))
        w.append(h/((k+1)*(a-b*z)))
    return acb_series(w)


def primitive(row):
    n = len(row)
    v = acb.dft(row)
    v[0] = acb(0)
    for i in range(1, n):
        v[i] /= acb(0, i if i <= n//2 else i-n)
    return acb.dft(v, inverse=True)


def columns(g, a, nu, f, n=10240, depth=12):
    """Enclose the eight columns through degree depth-1 in f-f_tangent."""
    ctx.cap = depth+1
    _, _, _, d, c, e, p, q, _, _ = g
    step = 2*arb.pi()/n
    data = [acb_series([0]) for _ in range(8)]
    block = []
    for i in range(n):
        t = acb(i*step, arb('.19'))
        X, Y = t.cos(), t.sin()
        J, Jt = p*X*X + q*Y*Y, 2*(q-p)*X*Y
        z = profile(J, f, nu, depth)
        Q, K = 1-z, 1-z*J
        zt = -nu*z*Jt/(nu*J+K/Q)
        U, W = z.sqrt()*X, z.sqrt()*Y
        Ut, Wt = -W+U*zt/(2*z), U+W*zt/(2*z)
        Kt = -zt*J-z*Jt
        x, y, yt = c*U+e*W, c*W-e*U, c*Wt-e*Ut
        A1 = a[0] + a[1]*Q + a[2]*Q**2
        A2 = a[3] + a[4]*Q + a[5]*Q**2
        A0 = Q*(a[2]*W-a[5]*U)/2
        T = a[7] + a[8]*x + a[9]*x**3 + a[10]*x**5
        den = Q*K
        angle = (A1*Wt - A2*Ut + A0*zt - a[6]*Kt)/den
        mass = (A1*W.derivative() - A2*U.derivative()
                + A0*z.derivative() - a[6]*K.derivative())/den
        for j, val in enumerate((z/Q, z/den, z*z/den, U*Wt/den)):
            data[j] += val
        for j, (P, nt, nf, Pt) in enumerate((
                (U, Wt, W.derivative(), Ut), (W, -Ut, -U.derivative(), Wt))):
            w = nt/den
            data[j+4] -= (w + nu*w.derivative())*P/K
            data[j+4] -= nu*nf/den*(Pt-Kt*P/K)/K
        block.append((angle, mass, T/den, yt/(y+d)))
    Nf = [primitive([(j+1)*b[j+1] for b, _, _, _ in block])
          for j in range(depth)]
    for i, (angle, mass, tau, ell) in enumerate(block):
        diff = mass - acb_series([row[i] for row in Nf])
        data[6] += angle*diff
        data[7] -= ell*(diff-tau)

    decay = (-arb('.11')).exp()
    error = 100*n*arb('1e24')*decay**n/(1-decay)**2
    return [[(x[j]/n).real + arb(0, (error*200000**j).upper())
             for x in data] for j in range(depth)]


from flint import arb_series

def jets(g, m, X, omega):
    ctx.cap=29
    L,A,V,d,c,s,p,q,xp,xm = g
    ser = arb_series
    nu = 1/m
    def cut(x):
        Q,U,W = V-x*x,c*x+s*d,s*x-c*d
        return Q,U,W,1-p*U*U-q*W*W
    Qc,Uc,Wc,Kc = cut(X)
    assert Qc.real>0 and Kc.real>0 and Wc.real<0
    tang = -2*X*Kc-2*nu*Qc*(p*c*Uc+q*s*Wc)
    t = ser([0,1])
    Q,U,W,K = cut(X+t)
    h = 1-Q/Qc*((K/Kc).log()*nu).exp()
    assert h[2].real>0
    y = (t*ser([h[k+2]for k in range(ctx.cap-2)]).sqrt()).reversion()
    x = X+y
    Q,U,W,K = cut(x)
    Kx,Qx = -2*(p*c*U+q*s*W),-2*x
    v = [s+0*Q,s*Q,s*Q*Q-W*Q*Qx/2,-c+0*Q,-c*Q,-c*Q*Q+U*Q*Qx/2,-Kx]
    v += [-x**k*(Qx/Q+nu*Kx/K)for k in (0,1,3,5)]
    cuts = [(i*x.derivative()/(Q*K)).integral()for i in v]
    arcs = [ser([0])for _ in v]
    du = c*y
    via = Qc*(1-t*t)
    for j in range(13):
        node,wt = arb.legendre_p_root(13,j,weight=True)
        U = Uc+du*((1+node)/2)
        a = 1+U**2*(q-p)-q
        Q = via
        for _ in range(5):
            K = a+q*Q
            assert K[0].real>0
            b = via*((Kc/K).log()*nu).exp()
            resid = Q-b
            # Ignore exactly vanishing terms after each Newton step.
            resid = ser([0]*(2**_)+[resid[i]for i in range(2**_,ctx.cap)])
            Q -= resid/(1+nu*q*b/K)
        K = a+q*Q
        assert (1-Q-U*U)[0].real>0
        W = -(1-Q-U*U).sqrt()
        Qu = -2*nu*(q-p)*U*Q/(K+nu*q*Q)
        Wu = -(U+Qu/2)/W
        Ku = q*Qu+2*(q-p)*U
        v = [Wu,Q*Wu,Q*Q*Wu-W*Q*Qu/2,-1+0*Q,-Q,-Q*Q+U*Q*Qu/2,-Ku]
        for k,b in enumerate(v):
            arcs[k] += b*(du*wt/2)/(Q*K)
    w = ser([0,1])
    # Here w is sqrt(f_tangent - f), and the previous local variable
    # is sqrt(1-exp(f-f_tangent)).
    r = 1-(-w*w).exp()
    z = w*ser([r[k+2] for k in range(26)]).sqrt()
    S = sum(2*sum(v*(a[k]-b[k]) for v,a,b in zip(omega,cuts,arcs))*z**k
            for k in range(3,26,2))
    return [S[k] for k in range(3,26,2)]
