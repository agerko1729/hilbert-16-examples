"""Ordinary periods at a finite-exponent two-conic tangency.

All inequalities are strict Arb interval comparisons. See ordinary75.tex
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


def columns(g, a, nu, f, n=3072):
    """Enclose the eight columns through degree eight in f-f_tangent."""
    depth = 9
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


def eliminate(M):
    A = arb_mat([r[:7] for r in M[:7]])
    b = arb_mat([[-r[7]] for r in M[:7]])
    y = arb_mat([[v[0].mid()] for v in A.solve(b, algorithm="precond").tolist()])
    r = arb_mat([u[:7] for u in M[7:]])
    d = arb_mat([[u[7]] for u in M[7:]]) + r*y
    t = A.transpose().solve(r.transpose(), algorithm="precond")
    d += t.transpose()*(b-A*y)
    return A.det(), d[0,0], d[1,0]


def check():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Alien"))
    import finite_contact as fc

    for sign in (0, -1, 1):
        (C, D, _, m), omega = fc.data(sign)
        ctx.prec = 465
        g = fc.geometry(C, arb('.9'), 60, D)
        nu = 1/m
        f = tangent(g, nu)
        domain(g, omega, nu, f)
        if not sign:
            def E(j, k):
                Q = m*g[k]/(m+1)
                a, b, c = omega[j:j+3]
                return (m-1)*a + m*Q*b + (m+arb('1.5'))*Q*Q*c

            assert E(0, 0) > 400 and E(3, 1) < -arb('3e-6')
        det, d7, d8 = eliminate(columns(g, omega, nu, f))
        assert arb('8.13e13') < det < arb('8.14e13')
        assert -69926 < d8 < -69925
        print("Box", sign, "determinant", det.str(9), "D8", d8.str(9), flush=True)
        if sign:
            assert arb('1.2e-35') < -sign*d7 < arb('1.4e-35')
            print("D7", d7.str(11), flush=True)
    print("Ordinary signs and rank passed.")


if __name__ == '__main__':
    check()
