"""Proposals for dyadic panels on the seven regular central arcs of the concrete field.

The formal checker independently verifies its parameter boxes, endpoint
ordering, and the polynomial remainders on every panel.
"""
import decimal
from decimal import Decimal as Dec
import json
from pathlib import Path
import csv
from functools import lru_cache
decimal.getcontext().prec = 105
work = Path(__file__).resolve().parents[1]
inp = {a: Dec(x) / 10 ** 410 for a, x in json.loads((work / 'input.json').read_text()).items()}
p, q, d, g, m = (inp['p'], inp['q'], inp['d'], inp['g'], 2789)
w0 = inp['w0']
c, e = ((1 - w0 * w0) / (1 + w0 * w0), 2 * w0 / (1 + w0 * w0))
delta = q - p
a, b = (p * c * c + q * e * e, delta * c * e * d)
xm = inp['xm']
xp = 2 * b / a - xm
a0, a1, a2, a3, a4, a5 = (inp['a' + str(i)] for i in range(6))
t0, t1, t3, t5 = (inp['t' + str(i)] for i in [0, 1, 3, 5])
C = [p, q]
bet = [a2 / (2 * (m + 1)), a5 / (2 * (m + 1))]
aC = [a0, a3]
bC = [a1, a4]
cC = [a2 + bet[0], a5 + bet[1]]
A = 1 - 1 / q
V = 1 - d * d
rt = V.sqrt()


def U(x):
    return c * x + e * d


def W(x):
    return e * x - c * d


def Q(x):
    return V - x * x


def K(x):
    return a * (x - xm) * (xp - x)


def T(x):
    return t0 + x * (t1 + x * x * (t3 + x * x * t5))


def core(x):
    return T(x) / m + (bet[0] * W(x) - bet[1] * U(x)) * Q(x) ** 2


def Ncoef():
    """Coefficients of the wall primitive numerator after removing the constant factor."""
    v0 = e * a0 - c * a3 - 2 * g * b - t1 / m
    v1 = 2 * g * a
    v2 = -3 * t3 / m
    v4 = -5 * t5 / m
    b0 = e * a1 - c * a4 + (e * a2 - c * a5) * V
    b1 = -d * (c * a2 + e * a5)
    bn = 2 * (1 - Dec(1) / m)
    return (v0 * V + b0 * V * V, v1 * V + b1 * V * V + bn * t0, v2 * V - v0 - 2 * b0 * V + bn * t1, -v1 - 2 * b1 * V, v4 * V - v2 + b0 + bn * t3, b1, -v4 + bn * t5)

nc = Ncoef()


def N(x):
    y = 0
    for k in reversed(nc):
        y = k + x * y
    return y

sl = N(xm) / (a * (xp - xm) * Q(xm) ** 2)
sr = -N(xp) / (a * (xp - xm) * Q(xp) ** 2)
cl = a * (sl * xp + sr * xm)
cr = -a * (sl + sr)
y4 = -nc[6] / a
y3 = (2 * b * y4 + cr - nc[5]) / a
y2 = (2 * b * y3 + K(0) * y4 + cl - nc[4]) / a
y1 = (2 * b * y2 + K(0) * y3 - 2 * V * cr - nc[3]) / a
y0 = (2 * b * y1 + K(0) * y2 - 2 * V * cl - nc[2]) / a
d0 = y0 / V - V * y4
d2 = y2 + 2 * V * y4
l0 = (d0 + d2) / 2
l1 = (y1 + V * y3) / 2 + m * g
l2 = y3 / 2
l3 = (d0 - d2) / (4 * rt)


def reg(x):
    return y4 * x + (l0 * x + l1) / Q(x) + l2 * Q(x).ln() + l3 * ((rt + x) / (rt - x)).ln()


def cut(u, v):
    return reg(v) - reg(u) + (sr - sl) * (K(v) / (a * (v - xm) * (xp - u))).ln() + m * sl * (Q(u) / Q(v)).ln()


def solve(f, l, r):
    for i in range(350):
        u = (l + r) / 2
        if f(u):
            r = u
        else:
            l = u
    return l


def mark(k):
    rows = (work / 'integer77.csv').read_text(encoding='utf-8').splitlines()
    for line in csv.reader(rows):
        if line[0] == 'UC%02d' % k:
            l = (Dec(line[4]) + Dec(line[5])) / 2
            t = l if line[3] == 't' else A * ((l + (q * A / m).ln()) / m).exp()
            return solve(lambda x: K(x) < (t / Q(x)) ** m, Dec(0), xp)

    raise ValueError(f'Missing input bracket UC{k:02}')


def setup(v):
    """Recover the opposite contact, Q at the turn and signed arc endpoints."""
    qj = Q(v)
    kj = K(v)
    u = solve(lambda u: K(u) > kj * (qj / Q(u)) ** m, xm, Dec(0))
    r = solve(lambda r: q * r - (q - 1) > kj * (qj / r) ** m, A, Dec(1))
    ya = -(1 - Q(u) / r).sqrt()
    yb = (1 - qj / r).sqrt()
    return (u, v, qj, kj, r, ya, yb)

bits, slots, cap = (230, 552, 64)
S = 2 ** bits
B = 2 ** slots


def unpack(n, x):
    a = []
    for i in range(n):
        if not x:
            break
        y = (x + B // 2) >> slots
        a.append(x - (y << slots))
        x = y
    return a


def head(x):
    return ((x + B // 2) & (B - 1)) - B // 2


@lru_cache(None)
def masks(n):
    unit = ((1 << n * slots) - 1) // (B - 1)
    return (unit * (B // 2 + S // 2), unit * (S - 1), unit * (S // 2))


def rounded(n, x):
    b, m, c = masks(n)
    return (x + c - ((x + b) & m)) >> bits


def crop(x):
    b = 1 << cap * slots
    return ((x + b // 2) & (b - 1)) - b // 2


def bare(z, w):
    return crop(rounded(2 * cap, z * w))


class Fail(Exception):
    """The interval is too wide for this proposal. The caller subdivides it."""


class M:
    """Packed coefficients, length, upper bound for coefficient norm and absolute error."""

    def __init__(self, x, n, mu, e):
        self.x = x
        self.n = n
        self.mu = mu
        self.e = e

    def __neg__(v):
        return M(-v.x, v.n, v.mu, v.e)

    def __add__(u, v):
        if not isinstance(v, M):
            v = lit(v)
        return M(u.x + v.x, max(u.n, v.n), u.mu + v.mu, u.e + v.e)

    def __sub__(u, v):
        return u + -v

    def __radd__(u, v):
        return u + v

    def __rsub__(u, v):
        return -u + v

    def __rmul__(u, v):
        return u * v

    def __mul__(u, v):
        if not isinstance(v, M):
            v = lit(v)
        w = u.mu * v.mu
        if 4 * w >= B:
            raise Fail
        n = u.n + v.n
        if n > 360:
            raise Fail
        z = rounded(n, u.x * v.x)
        e = (u.e * (v.mu + v.e) + u.mu * v.e) // S + 1 + n
        wt = w // S + 1 + n
        if n > cap and 4 * wt < B and (2 * abs(z) <= 1 << slots * cap):
            n = cap
        if e > 10 ** 4 * S:
            raise Fail
        return M(z, n, wt, e)

    def local(u):
        pp = unpack(u.n, u.x)
        return M(u.x, len(pp), sum(map(abs, pp)), u.e)

    def __pow__(u, n):
        v = u
        for k in bin(n)[3:]:
            v = v * v
            if k == '1':
                v = v * u
        return v

    def geo(u, n):
        """Evaluate the n-term geometric sum by repeated squaring."""
        p = u
        s = lit(1)
        for k in bin(n)[3:]:
            s = s + p * s
            p = p * p
            if k == '1':
                s = s + p
                p = p * u
        return s

    def inv(u, root=False):
        """Approximate the reciprocal or inverse square root and estimate its residual."""
        x = crop(u.x)
        v = head(x)
        if v <= 0:
            raise Fail
        if root:
            y = S
            for _ in range(18):
                y = (y + S ** 3 // (v * y)) // 2
            for _ in range(6):
                y = bare(y, bare(S // 2, 3 * S - bare(x, bare(y, y))))
        else:
            y = S * S // v
            for _ in range(6):
                y = bare(y, 2 * S - bare(x, y))
        yy = M(y, cap, 0, 0).local()
        if root and yy.mu > 2 * head(y):
            raise Fail
        err = (u * yy * yy - 1 if root else u * yy - 1).local()
        yy.e = 100 * (err.mu + err.e)
        return yy

    def integral(u):
        """Integral on the standard panel [-1,1]. Odd coefficients cancel."""
        v = unpack(u.n, u.x)
        return (2 * sum((c // n for n, c in enumerate(v, 1) if n % 2)), 2 * (u.e + sum((c % n for n, c in enumerate(v, 1)))))


def lit(x, err=None):
    k = int(x * S)
    if err is None:
        err = 16 if isinstance(x, Dec) else 0
    return M(k, 1, abs(k), err)

var = M(S * B, 2, S, 0)


def hn(i, z):
    return lit(aC[i]) + lit(bC[i]) * z + lit(cC[i]) * (z * z)


def hh(i, z):
    return 2788 * lit(aC[i]) + 2789 * lit(bC[i]) * z + 2790 * lit(cC[i]) * (z * z)


def hm(i, z, u):
    r = (1 - u).local()
    g = r.geo(2788)
    b = 1 + r * g
    return (lit(aC[i]) * g + lit(bC[i]) * z * b + lit(cC[i]) * (z * z) * (1 + r * b)) * (1 + 2789 * u)


def arc(s, qj, kj, r, slope_only=False):
    """Evaluate the integrands on the signed turning coordinate."""
    n = (1 - s * s).local()
    z = r * n
    iz = z.inv()
    k = kj * (qj * iz) ** 2789

    def ker(i):
        rad = (lit(q) * r + k * n.geo(2789) if i else 1 - lit(p) + lit(p) * z - k) * lit(1 / delta)
        im = rad.inv(True)
        f = r * (1 if i else s) * lit(1 / delta) * im * (iz * iz)
        if slope_only:
            return f * hh(i, z)
        return (f * hm(i, z, k * lit(1 / C[i]) * iz), f * hh(i, z))
    v, w = (ker(1), ker(0))
    if slope_only:
        return v - w
    return [v[j] - w[j] for j in [0, 1]]


def leg(t, u):
    x = lit(xm) + lit(u - xm) * t
    ux = lit(c) * x + lit(e * d)
    wx = lit(e) * x - lit(c * d)
    z = lit(V) - x * x
    ku = lit(a) * (x - lit(xm)) * (lit(xp) - x)
    zU = z - ku * lit(1 / q)
    zW = z - ku * lit(1 / p)
    te = lit(t0) + x * (lit(t1) + x * x * (lit(t3) + x * x * lit(t5)))
    td = lit(t1) + x * x * (3 * lit(t3) + x * x * 5 * lit(t5))
    tm = lit(Dec(1) / m)
    bd = lit(bet[0]) * wx - lit(bet[1]) * ux
    zd = -2 * x
    cm = te * tm + bd * z * z
    cd = td * tm + lit(e * bet[0] - c * bet[1]) * z * z + bd * 2 * z * zd
    iz = lit(1 / Q(u))
    return [((z * iz).local() ** 2787 * (2788 * zd * cm + z * cd) + lit(Q(u)) * ((zU * iz).local() ** 2788 * hn(1, zU) * lit(c) - (zW * iz).local() ** 2788 * hn(0, zW) * lit(e))) * lit(1 / (a * (xp - u) * Q(u) ** 2))]


def adaptive(f, lo, hi, prec, show=False):
    panels = []
    tol = Dec(10) ** (-prec)

    def recur(j, k):
        l, r = (lo + (hi - lo) * (Dec(h) / 2 ** k) for h in [j, j + 1])
        b = lit((r - l) / 2)
        s = lit((r + l) / 2) + b * var
        try:
            val = [(b * z).integral() for z in f(s)]
            bad = max((w[1] for w in val)) > S * tol
        except Fail:
            bad = True
        if bad:
            if k > 45:
                raise Fail(str((j, k)))
            recur(j * 2, k + 1)
            recur(j * 2 + 1, k + 1)
        else:
            panels.append((j, k, [Dec(v) / S for v, e in val], [Dec(e) / S for v, e in val]))
            if show:
                print(j, k, *[float(e) / S for v, e in val], flush=True)
    recur(0, 0)
    acc = [sum((p[2][i] for p in panels)) for i in range(len(panels[0][2]))]
    errs = [sum((p[3][i] for p in panels)) for i in range(len(panels[0][3]))]
    return (acc, errs, [(j, k) for j, k, _, _ in panels])


def run(x, k, pr=43, show=False):
    """Correct the candidate right contact once and return a proposed partition."""
    u, v, qj, kj, r, l, h = setup(x)
    if show:
        print(k, 'start', float(v), flush=True)
    av, ae, pns = adaptive(lambda s: arc(s, lit(qj), lit(kj), lit(r)), l, h, pr, show)
    lv, le, qns = adaptive(lambda t: leg(t, u), Dec(0), Dec(1), pr, show)
    wall = cut(u, v)
    y = wall + core(v) / (qj * kj) - lv[0] + av[0]
    der = (wall + g / Q(u) - g / Q(v) + av[1] - y) * m
    fp = -2 * v / qj + 2 * (b - a * v) / (m * kj)
    z = v - y / (der * fp)
    print(k, len(pns), len(qns), 'val', str(y)[:44], float(y), 'der', float(der), 'error', float(ae[0]), float(le[0]), 'newton', str(z)[:49], flush=True)
    return (z, pns, qns)
