"""Proposal of bivariate trajectory and primitive polynomials."""

from functools import lru_cache
import math
from pathlib import Path
import sys

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import models as md

ctx.prec = 300
num = lambda y: arb(str(y)).mid()
p, q, c, e, d, g, xm, xp, ak, sl, sr, l0, l1, l2, l3, y4 = map(
    num,
    [
        md.p,
        md.q,
        md.c,
        md.e,
        md.d,
        md.g,
        md.xm,
        md.xp,
        md.a,
        md.sl,
        md.sr,
        md.l0,
        md.l1,
        md.l2,
        md.l3,
        md.y4,
    ],
)
aa, bb, cc = (list(map(num, h)) for h in (md.aC, md.bC, md.cC))
delta = q - p
A = (1 - 1 / q).mid()
B = (1 - 1 / p).mid()
m = 2789
xi = num(md.inp["xi"])
Q = lambda x: 1 - d * d - x * x
K = lambda x: ak * (x - xm) * (xp - x)
X = lambda i, x: (c * x + e * d) if i else e * x - c * d
rt = (1 - d * d).sqrt()


def smooth(x):
    return (
        y4 * x
        + (l0 * x + l1 - g) / Q(x)
        + (l2 - m * sl) * Q(x).log()
        + l3 * ((rt + x) / (rt - x)).log()
        + (sr - sl) * (xp - x).log()
    )


def solve(lo, hi, f):
    for _ in range(ctx.prec - 20):
        mid = ((hi + lo) / 2).mid()
        val = f(mid)
        if val > 0:
            hi = mid
        elif val < 0:
            lo = mid
        else:
            break
    return mid


ctx.prec = 430


@lru_cache(None)
def cheb(n):
    """Nodes including both endpoints and the inverse Vandermonde matrix."""
    x = [(arb.pi() * j / n).mid().cos().mid() for j in range(n + 1)]
    # exact endpoints
    x[0], x[n] = arb(1), arb(-1)
    A = arb_mat([[(v**k).mid() for k in range(n + 1)] for v in x]).inv()
    return x, arb_mat([[A[j, k].mid() for k in range(n + 1)] for j in range(n + 1)])


def HI(i, z):
    """Scaled numerator of the weighted integral density on axis i."""
    return 2788 * aa[i] + 2789 * bb[i] * z + 2790 * cc[i] * z * z


def arcU(j, l):
    """Use the first rotated coordinate on the entire cap."""

    def arc(R, L, t, kap):
        u0, u1 = X(True, R), X(True, L)
        v = (u1 - u0) / (2 * l)
        u = (u0 + v * (t + 1 + 2 * j)).mid()
        q0 = ((q - 1 - delta * u * u) / q).mid()
        z = max(Q(R).mid(), q0)
        for r in range(120):
            k = kap(z).mid()
            h = ((k - q * (z - q0)) / (q + m * k / z)).mid()
            if abs(h) < num("1e-92"):
                break
            z = (z + h).mid()
        w = -(1 - z - u * u).sqrt()
        IU = HI(True, z) * v / (z * (q * z + m * k))
        IW = -HI(False, z) * v * u / (z * w * (q * z + m * k))
        return u, w, z, k, IU, IW

    return arc


def ints(mats, prec):
    """Integrate the two density polynomials and round all six polynomials."""
    out = []
    for mid, h in enumerate(mats):
        mat = []
        for i in range(h.nrows()):
            row = []
            if mid > 3:
                row.append(0)
            for j in range(h.ncols()):
                v = h[i, j].mid() * 2**prec
                if mid > 3:
                    v = v / (j + 1)
                row.append(int((v.mid() + 1 / arb(2)).floor().mid().unique_fmpz()))
            while row and row[-1] == 0:
                row.pop()
            mat.append(row)
        while mat and not mat[-1]:
            mat.pop()
        out.append(mat)
    return out


def diff(h):
    return [[(j + 1) * v for j, v in enumerate(row[1:])] for row in h]


D = 2**22


def rnd(x):
    return int((x.mid() + arb(1) / 2).floor().mid().unique_fmpz())


def value(f, v):
    z = 0
    for c in reversed(f):
        z = z * v + c
    return z


def trace(h, v):
    return [value(row, v) for row in h]


def add(h0, h1, sign=1):
    return [
        (h0[i] if i < len(h0) else 0) + sign * (h1[i] if i < len(h1) else 0)
        for i in range(max(len(h0), len(h1)))
    ]


def trim(h):
    while h and h[-1] == 0:
        h.pop()
    return h


def mass(mat):
    return sum(abs(v) for row in mat for v in row)


def span(mat):
    x = mat[0][0] if mat and mat[0] else 0
    t = mass(mat) - abs(x)
    return x - t, x + t


def loss(h, n, stage):
    """Bound the growth of the propagated contour error using the fall in Q."""
    z, p = h[2:4]
    M = 1 << n
    if (
        span(z)[0] < (M * 7 // 10 if stage else M // 25)
        or span(z)[1] > 3 * M // 2
        or mass(p) > 2 * M
    ):
        return -1
    if any(mass(diff(h[i])) > (2 if i < 2 else 100 if stage else 100000) * M for i in (0, 1, 4, 5)):
        return -2
    hd = diff(z)
    k = max(0, math.ceil(-11156 * span(hd)[0] / span(z)[0]))
    while k > 0:
        if (
            span([add([v * (k - 1) for v in u], [v * 11156 for v in w]) for u, w in zip(z, hd)])[0]
            < 0
        ):
            break
        k -= 1
    return k


@lru_cache(None)
def walls(a, b, n):
    """Match the two wall contacts by equality of K times Q to power m."""
    a, b = arb(a) / D, arb(b) / D
    x, U = cheb(n)
    dat = []
    for u in x:
        r = ((b + a + (b - a) * u) / 2).mid()
        kap = lambda z, q=Q(r).mid(), k=K(r).mid(): k * (q / z) ** m
        l = solve(xm, xi, lambda t: K(t) - kap(Q(t)))
        dat.append((r, l, kap))
    return dat


def poly1(a, b, n, nx, f):
    x, U = cheb(nx)
    mat = U * arb_mat([[f(r, l)] for r, l, _ in walls(a, b, nx)])
    return [rnd(mat[k, 0] * 2**n) for k in range(nx + 1)]


def sample(a, b, n, nx, ny, arc):
    """Interpolate in wall position and arc parameter, forcing endpoint agreement."""
    x, U = cheb(nx)
    y, V = cheb(ny)
    data = [[tuple(w.mid() for w in arc(r, l, t, kap)) for t in y] for r, l, kap in walls(a, b, nx)]
    planes = [U * arb_mat([[row[i] for row in d] for d in data]) for i in range(6)]
    target = [
        [[2 * rnd(q[j, i] * 2 ** (n - 1)) for j in range(nx + 1)] for i in [ny, 0]]
        for q in planes[:4]
    ]
    hs = ints([q * V.transpose() for q in planes], n)
    for i in range(4):
        hs[i] += [[] for _ in range(nx + 1 - len(hs[i]))]
        for j, row in enumerate(hs[i]):
            a, b = [target[i][k][j] for k in [0, 1]]
            row.extend([0] * max(0, 2 - len(row)))
            row[0] = (a + b) // 2 - sum(row[2::2])
            row[1] = (b - a) // 2 - sum(row[3::2])
            trim(row)
    return hs


def scorepoly(ws, f, g):
    """Assemble the wall difference and the two primitive differences."""
    y = add(f, g, -1)
    for h, _, _ in ws:
        for i, op in [(4, -1), (5, 1)]:
            y = add(y, add(trace(h[i], 1), trace(h[i], -1), -1), op)
    return y


def packData(a, b, n, bits, stage, ws, nx):
    lt = poly1(a, b, n, nx, lambda r, l: l)
    wl = poly1(a, b, n, nx, lambda r, l: smooth(l))
    wr = poly1(a, b, n, nx, lambda r, l: smooth(r))
    return [a, b, n, bits, int(stage), ws, lt, wr, wl, scorepoly(ws, wr, wl)]


def arcShell(s0, s1, j, l):
    """Use the logarithmic ratio of the K values as the independent variable."""
    t0 = arb(s1 - s0) / (2 * l)

    def arc(R, L, t, kap):
        s = (t0 * (t + 1 + 2 * j) + s0).mid()
        z = (Q(R) * (s / m).exp()).mid()
        k = (K(R) * (-s).exp()).mid()
        u = ((q - 1 + k - q * z) / delta).sqrt()
        w = -((p * z + 1 - p - k) / delta).sqrt()
        iu = -t0 * HI(True, z) / (2 * m * delta * z * u)
        iw = t0 * HI(False, z) / (2 * m * delta * z * w)
        return u, w, z, k, iu, iw

    return arc


def axis(first, s0, s1, j, l):
    """Connect the beginning or end of a shell chart to a wall contact."""

    def arc(R, L, t, kap):
        i = first
        a0 = X(i, R) if s0 < 0 else arcShell(s0, s0, 0, 1)(R, L, t, kap)[0 if i else 1]
        a1 = X(i, L) if s1 < 0 else arcShell(s1, s1, 0, 1)(R, L, t, kap)[0 if i else 1]
        slope = (a1 - a0) / (2 * l)
        v = (a0 + slope * (t + 1 + 2 * j)).mid()
        C = q if first else p
        dd = -delta if first else delta
        q0 = ((C - 1 + dd * v * v) / C).mid()
        z = max((Q(R) * (K(R).log() / m).exp()).mid(), q0)
        for _ in range(120):
            k = kap(z).mid()
            h = ((k - C * (z - q0)) / (C + m * k / z)).mid()
            if abs(h) < num("1e-118"):
                break
            z = (z + h).mid()
        oth = (1 - z - v * v).sqrt() * (-1 if first else 1)
        fi = HI(i, z) * slope / (z * (C * z + m * k))
        gi = -HI(not i, z) * slope * v / (z * oth * (C * z + m * k))
        if i:
            return v, oth, z, k, fi, gi
        return oth, v, z, k, gi, fi

    return arc


def getarcs(a, b, lmax):
    """Start with the second rotated coordinate if needed, then use shells and U."""
    first, tail = 0, min(lmax, math.floor(0.26 * float((A / Q(arb(a) / D)).log() * 2789)))
    arcs = []
    if b / D > 0.52:
        first = 1
        arcs.append(lambda j, l: axis(False, -1, 1, j, l))
    if tail > 0:
        while first < tail:
            jump = min(max(first * 2, 1), tail)
            arcs.append(lambda j, l, f=first, g=jump: arcShell(f, g, j, l))
            first = jump
    if not arcs:
        tail = -1
    arcs.append(lambda j, l: axis(True, tail, -1, j, l))
    return arcs


def V(s):
    """Elementary primitive for comparison with the tail of the second arc integral."""
    scale = (delta / (p - 1)).sqrt()
    a = 2788 * aa[0] * p / (2 * (p - 1) ** 2)
    b = (a + 2789 * bb[0] / (p - 1)) / scale
    c = 2790 * cc[0] / p
    return a * s / (1 + (scale * s) ** 2) + b * (scale * s).atan() + c * s


def reproduce(row):
    """A digit k in the subdivision represents a panel of relative length 2^(-k)."""
    a, b, n, bits, high, nx, ny = map(int, row[:7])
    groups = row[7].split("/")
    charts = [arcU] if len(groups) == 1 else getarcs(a, b, 80)
    assert len(groups) == len(charts)
    ws = []
    for group, chart in zip(groups, charts):
        k = 0
        for exponent in group:
            size = 2 ** int(exponent)
            assert 128 % size == 0 and k % (128 // size) == 0
            j = k // (128 // size)
            h = sample(a, b, n, nx, ny, chart(j, size))
            gain = loss(h, n, high)
            assert 0 <= gain <= 8
            ws.append((h, gain, None))
            k += 128 // size
        assert k == 128
    return packData(a, b, n, bits, high, ws, nx)
