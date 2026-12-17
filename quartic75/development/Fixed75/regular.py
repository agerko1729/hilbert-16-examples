"""Realize the first six full-oval columns of Twist/ordinary75.py over Q."""

from flint import fmpq


def _axis(k, m, a, y):
    """Unsigned correction A(Q) P dR + B(Q) R dP for the shift along P."""
    t = m*(k-1)/(k*(m+1))
    e0, e1, e2 = (m-1)*a[0], m*a[1], (m+fmpq(3, 2))*a[2]
    et = e0 + t*(e1 + t*e2)
    if et == 0:
        raise ValueError("The unit shift requires E(t) nonzero")
    u = y*(m-1)/et
    v = u/(k*(m+1))
    c0, c1 = v*(e1 + t*e2), v*e2
    A = ((m-2)*c0/(2*(m-1)), c1/2)
    B = (-m*c0/(2*(m-1)), -c1/2)
    return u, A, B


def regular(p, q, m, omega, Y):
    """Return uU, uW, r, s for K + eps*(uU*U + uW*W) and omega + eps*dw.

    omega has entries A1[0:3], A2[0:3], G, t0, t1, t3, t5. Y contains
    six multipliers, ending with those for (U,dW) and (W,-dU).
    dw = W*(r[0]+r[1]*Q+r[2]*K)*dU + U*(s[0]+s[1]*Q+s[2]*K)*dW.
    Both K in dw and dK in the original omega use the centered conic.
    All inputs and outputs are exact rationals.
    """
    p, q, m = map(fmpq, (p, q, m))
    if not (1 < p < q and m > 2):
        raise ValueError("Expected 1 < p < q and m > 2")
    if len(omega) != 11 or len(Y) != 6:
        raise ValueError("Expected eleven base coefficients and six multipliers")
    a = list(map(fmpq, omega[:6]))
    y1, y2, y3, y4, y5, y6 = map(fmpq, Y)
    uU, AU, BU = _axis(p, m, a[:3], y5)
    uW, AW, BW = _axis(q, m, a[3:], y6)
    r = [-y2-y3 + BU[0]-AW[0], y3 + BU[1]-AW[1], -y1]
    s = [y2+y3+y4 + AU[0]-BW[0], -y3 + AU[1]-BW[1], y1]
    return uU, uW, r, s


def check(p, q, m, omega):
    """Check the six unit columns as exact polynomial identities."""
    from flint import fmpq_mpoly_ctx

    Q, K = fmpq_mpoly_ctx.get(("Q", "K")).gens()
    for j in range(6):
        Y = [fmpq(int(i == j)) for i in range(6)]
        uU, uW, r, s = regular(p, q, m, omega, Y)
        R = r[0] + r[1]*Q + r[2]*K
        S = s[0] + s[1]*Q + s[2]*K
        if j < 4:
            assert uU == uW == 0
            F = (K, 1, 1-Q, 0)[j]
            assert R == -F and S == F + Y[3]
        else:
            if j == 4:
                assert uW == 0
                k, u, sign, a, A, B = p, uU, 1, omega[:3], S, R
            else:
                assert uU == 0
                k, u, sign, a, A, B = q, uW, -1, omega[3:6], R, S
            assert r[2] == s[2] == 0
            w = a[0] + Q*(a[1] + Q*a[2])
            E = (m-1)*w + Q*w.derivative(0) + fmpq(1, 2)*a[2]*Q**2
            DB = (m-1)*B + Q*B.derivative(0)
            shift = sign*u*E
            correction = (k*Q+m*K)*(B-A) - 2*(k-1-k*Q+K)*DB
            assert shift + correction == sign*(m-1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificate checks are enabled")
    a = [fmpq(n, 7) for n in (3, -14, 7, -11, 13, -8, 5, 1, 2, 3, 4)]
    check(fmpq(9, 8), fmpq(25, 2), fmpq(5146, 7), a)
    print("All six polynomial identities passed for the test data.")
