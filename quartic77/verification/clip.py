"""Exact rational sign tests for the two cap scales and the ordinary ovals."""
from fractions import Fraction as F


def polynomial():
    """Coefficients of prod(z-i/21), in ascending order."""
    p = [F(1)]
    for i in range(1, 21):
        a = [F(0)] * (1 + len(p))
        for j, value in enumerate(p):
            a[j] -= F(i, 21) * value
            a[j+1] += value
        p = a
    return p


def cap(p, y):
    return sum(4 * (-1)**j * p[2*j-1] * y**(2*j+1) / (2*j+1)
               for j in range(1, 11))


def check():
    if not __debug__:
        raise RuntimeError("This verifier requires assertions")
    p = polynomial()
    d_lo, d_hi = 3060000, 3080000
    c_lo, c_hi = 7200000, 7300000
    assert p[19] == -10 and sum(map(abs, p)) < 2**20
    tol = F(1, 10**10)

    inner = [F(i, 100) for i in (4, 10, 18, 28, 42, 60, 90, 150, 300, 500)]
    ordinary = [F(2*j+1, 42) for j in range(21)]
    for label, probes, test in (
            ("inner cap", inner, lambda y: cap(p, y)),
            ("ordinary", ordinary, lambda z: sum(a*z**i for i, a in enumerate(p)))):
        assert all(x < y for x, y in zip(probes, probes[1:]))
        signs = []
        for i, x in enumerate(probes):
            t = test(x)
            assert (-1)**i * t * d_lo > tol
            signs.append("+" if t > 0 else "-")
        print(label, " ".join(map(str, probes)))
        print("signs", "".join(signs))
    assert -40*F(d_lo, 21) + F(c_hi, 4) < -1000000
    assert -40*F(d_hi, 21) + c_lo > 1000000
    print("outer cap 1/2 1")
    print("signs -+")
    print("All 33 limiting signs have absolute margins above 1e-10.")


if __name__ == "__main__":
    check()
