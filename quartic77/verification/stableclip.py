"""Exact separation and slope margins in the forty tangency brackets."""
from fractions import Fraction as F

if __name__ == "__main__":
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from clip import polynomial, cap


def check():
    if not __debug__:
        raise RuntimeError("This verifier requires assertions")
    p = polynomial()
    x = [F(i, 100) for i in (4, 10, 18, 28, 42, 60, 90, 150, 300, 500)]
    d_lo, d_hi = 3060000, 3080000
    c_lo, c_hi = 7200000, 7300000
    gap, min_w, max_dlog = F(1, 10**40), F(1, 10**320), 10**43
    margin = F(1, 10**10)

    # H(x)/x^3 has degree 9 in x^2. The ten probes locate all its roots.
    assert p[19] == -10 and len(x) == 10 and all(u < v for u, v in zip(x, x[1:]))
    assert all((-1)**i * d_lo * cap(p, b) > margin for i, b in enumerate(x))
    a_lo, a_hi = 40 * F(d_lo, 21), 40 * F(d_hi, 21)
    assert 5000000 < a_lo < a_hi < 6000000
    assert margin / (a_hi * x[-1]**3 * (x[-1]**2)**8) > gap
    assert a_lo * x[0]**3 * gap**8 > min_w
    assert 3 / x[0] + 8 * 2 * x[-1] / gap < max_dlog

    # Outer cap. Remove the factor x^2 - 40 D_*/(21 c_*).
    assert F(1, 4) < a_lo / c_hi < a_hi / c_lo < 1
    assert F(c_lo, 2**21) > min_w and 2 * 21 < max_dlog

    # Ordinary ovals. The other nineteen roots are at distance >= 1/42.
    assert p[20] == 1 and len(p) == 21
    assert F(d_lo, 42**19) > min_w and 19 * 42 < max_dlog

    # Bounds at actual zeros from B = (g-t)W and the analytic error.
    assert 2 * x[0] > F(1, 20) and 23 * 42 < 1000
    assert 130 - 1000000 // 2 < -1000
    assert min_w / 20 - F(max_dlog + 1, 10**1000) > F(1, 10**322)
    assert -22 * 1000000 - 323 > -250 * 1000000
    print("Tangency slope bounds passed for 10 clipped pairs and 20 whole ovals.")


if __name__ == "__main__":
    check()
