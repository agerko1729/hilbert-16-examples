"""Ball evaluation of the normalized upper reference for centered conics.

All inputs must already enclose the exact parameters at the working precision.
Set flint.ctx.prec (bits) or flint.ctx.dps (decimal digits) *before* converting
the rational inputs. Neither geometry nor calibration changes that precision.
"""
from flint import arb, ctx


def geometry(p, q, d, c, e):
    """Make the contact geometry from p, q, d and a unit pair c, e."""
    p, q, d, c, e = map(arb, (p, q, d, c, e))
    # Exact orthogonality is a premise on the rational inputs.
    if not (1 < p < q and d > 0 and (c*c + e*e).contains(1)):
        raise ValueError("Expected nested conics, a positive cut and a unit pair")
    L, A, V = 1-1/p, 1-1/q, 1-d*d
    a, b = p*c*c + q*e*e, (q-p)*c*e*d
    f = 1-(p*e*e + q*c*c)*d*d
    if not f > 0:
        raise ValueError("The cut must cross K=0 on both sides of x=0")
    z = (b*b + a*f).sqrt()
    return L, A, V, d, c, e, p, q, (b+z)/a, (b-z)/a


def calibration(g, m):
    """Return eleven Arb balls in order A1[0:3], A2[0:3], G, T[0,1,3,5]."""
    L, A, V, d, c, e, p, q, xp, xm = g
    m = arb(m)
    half = arb(1)/2
    k = L/A
    if not (m > 0 and not m.cos_pi().contains(0)):
        raise ValueError("Expected m>0 away from half-integers")
    beta = arb.pi().sqrt() * (m.lgamma() - (m+half).lgamma()).exp()
    a = half-m
    closed = beta*m.tan_pi()
    scale = k**(-a)

    def endpoint(x):
        U, W = c*x+e*d, e*x-c*d
        r = (V-x*x)/A
        if not 0 < k < r < 1:
            raise ValueError("Cannot certify 0 < L/A < Q(x)/A < 1")
        # Small-k moment via the complementary incomplete beta.
        v = scale * (closed-(k/r).beta_lower(a, half))/(2*(r-k).sqrt())
        # Peak moment. Use the smaller incomplete beta argument.
        if r < half:
            w = beta-r.beta_lower(m, half)
        else:
            w = (1-r).beta_lower(half, m)
        w /= 2*(1-r).sqrt()
        rm = r**m
        b = (rm + 2*m*k*v)/(2*m+1)
        h = (rm + 2*m*w)/(2*m+1)
        return ([-W*v, -W*A*b, -W*L*A*b, U*w, U*A*h, U*A*A*h, arb(0)]
                + [rm*x**i/(r*m) for i in (0, 1, 3, 5)])

    return [u-v for u, v in zip(endpoint(xp), endpoint(xm))]


def _sample():
    # Exact rational substitutes near the contact point.
    t = arb(17)/90
    c, e = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    g = geometry("1.0257527", "12.5318037", ".2576197", c, e)
    return g, arb("735.06228943154")


def _check(digits):
    from time import perf_counter

    ctx.dps = digits + (3000 if digits >= 16000 else 80)
    g, m = _sample()
    if digits >= 16000:
        assert max(u.rad() for u in (*g, m)) < arb(10)**-(digits+1000)
    started = perf_counter()
    row = calibration(g, m)
    elapsed = perf_counter() - started
    eps = arb(10)**-digits
    assert len(row) == 11 and all(u.is_finite() and u.rad() < eps for u in row)
    assert row[6] == 0 and row[3] > arb(".04")
    # A concrete rounding test for a normalized coefficient with exact inputs.
    x = -sum(u for i, u in enumerate(row) if i != 3)/row[3]
    nearest = (x*10**digits + arb(1)/2).floor().unique_fmpz()
    assert nearest is not None and abs(x-arb(nearest)/10**digits) < eps/2
    print(f"{digits} digits at {ctx.dps} dps, maximum row radius "
          f"{max(u.rad() for u in row).str(4)}, calibration in {elapsed:.3f} s",
          flush=True)
    return row


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise SystemExit("Run without -O so the certificate checks are enabled")
    previous = None
    for digits in map(int, sys.argv[1:] or [300, 500, 16000]):
        row = _check(digits)
        if previous is not None:
            assert all(u.overlaps(v) for u, v in zip(previous, row))
        previous = row
