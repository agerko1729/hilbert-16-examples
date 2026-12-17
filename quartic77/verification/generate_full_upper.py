"""Recompute the scalar and bivariate inputs for the whole-oval upper bound.

Use --check, optionally with --band 1 (through 6). This is an expensive
comparison. It reads the Lean arithmetic layouts and checks every polynomial
input in the selected bands without writing files. Lean independently verifies
residuals and sign inequalities for the data in the project.

The first band combines two interpolation grids. The auxiliary grid is
labelled 0. For every grid, sample at 600 decimal digits and use integer
Lagrange interpolation in the height variable. All subsequent operations
round, match, or serialize integer coefficients.
"""
import argparse
import math
import re
from itertools import zip_longest
from pathlib import Path

from generate_full import NewLevel
from projective import C, PS, R, ctx, ev, mid, remdiv
from flint import fmpz_mat, fmpz_poly

proof = Path(__file__).resolve().parents[1] / "formal/lean/Quartic77/Upper/Full"
S = 1 << 2240

# Panel endpoints in units of 1/128. Each grid is specified by the count
# of interpolation nodes, the series order, two grid parameters and the edges.
near = [-128, -76, -50, -34, -20, -9, 9, 32, 68, 128]
reg = [
    [-128, -72, -40, -24, -12, -5, 5, 12, 26, 52, 86, 128],
    [-128, -72, -40, -24, -13, -7, 7, 18, 37, 68, 128],
    [-128, -68, -32, -14, -9, 9, 24, 52, 85, 128],
    [-128, -64, -30, -12, 12, 34, 67, 128],
    [-128, -62, -20, 20, 62, 128],
]


def init(n):
    if n < 2:
        return [(18, 1040, 80, 0, near), (160, 420, 12, 0, near)][n]
    return 188 - 8*(n-2), 310, 9, 95, reg[n-2]


def weight(n, o):
    """Compute integer coefficients of the Lagrange basis scaled by (n-1)!."""
    den = math.factorial(n-1)
    f = fmpz_poly([1])
    for i in range(n):
        f *= fmpz_poly([o-i-1, 1])
    ws = []
    for i in range(n):
        r = f // fmpz_poly([o-i-1, 1]) * math.comb(n-1, i) * ((-1)**(n-i-1))
        ws.append(r)
    return den, fmpz_mat([[v[i] for v in ws] for i in range(n)])


def panel(levels, sr, lo, hi):
    """Construct formal series in the local angle for one fixed height."""
    O = levels
    t = PS([R(lo+hi)/256, R(hi-lo)/256])
    u0 = O.U*(1-t*t) - 2*O.W*t
    w0 = O.W*(1-t*t) + 2*O.U*t
    j, k = u0*u0 + w0*w0, O.p*u0*u0 + O.q*w0*w0
    a0, b0 = O.U**2 + O.W**2, O.p*O.U**2 + O.q*O.W**2

    # Recover the radius by Newton iteration, doubling the angular series order.
    # 'sr' is the fraction of the squared tangency radius left at this height.
    if sr == 0:
        v = mid(((O.m*a0+b0)/(O.m*j+k)).sqrt())
    else:
        O.F = (1-sr*a0).log() + (1-sr*b0).log()/O.m
        v = (a0/j[0]).mid()
        for _ in range(11):
            a, b = 1-sr*v*j[0], 1-sr*v*k[0]
            v = (v + (O.m*(a.log()-O.F)+b.log())*a*b/((O.m*j[0]*b+k[0]*a)*sr)).mid()
        cap = ctx.cap
        ctx.cap = 1
        v = PS([v])
        while ctx.cap < cap:
            ctx.cap = min(2*ctx.cap, cap)
            v = PS(v.coeffs())
            a, b = 1-sr*v*j, 1-sr*v*k
            v = mid(v + (O.m*(a.log()-O.F)+b.log())*a*b/((O.m*j*b+k*a)*sr))
        v = mid(v.sqrt())

    u, w = v*u0, v*w0
    x, y = O.c*u + O.e*w, O.c*w - O.e*u
    a, b = 1-sr*j*v*v, 1-sr*k*v*v
    ab = a*b
    aa, al, ah, ba, bl, bh, g, t0_, t1_, t3, t5 = O.omega
    a1, a2 = aa + a*(al+a*ah), ba + a*(bl+a*bh)
    om = sr*a*(ah*w-bh*u)
    ou, ow = om*u-a2, om*w+a1
    du, dw = u.derivative(), w.derivative()
    n0 = ou*du + ow*dw
    r, s = O.rc, O.sc
    corr = w*(r[0]+r[1]*a+r[2]*b)*du + u*(s[0]+s[1]*a+s[2]*b)*dw
    det = u0*w0.derivative() - w0*u0.derivative()
    curl = (2*u*(b+O.p*a)*ow - 2*w*(b+O.q*a)*ou
            - ab*(u*(2*al+5*ah*a)+w*(2*bl+5*bh*a)))
    gd = mid(O.m*det*curl/(2*ab*(O.m*j*b+k*a)))
    g0 = gd.integral()
    g0 = mid(g0-ev(g0, R(-1)))
    shift = (O.uu*u+O.uw*w)/b
    common = mid(2*((corr-shift*n0)/ab+shift*gd/O.m))
    n = mid(n0/ab)
    evv = mid((t0_+g*O.m*b)/ab)
    tor = mid((x*(t1_+sr*x*x*(t3+sr*t5*x*x)))/ab)
    return t, mid(y), g0, common, n, evv, tor, v


def level(O, r, edges, poles):
    """Match the angular correction and remove the pole pair in the first band."""
    sr = (1-r).mid()
    out = [panel(O, sr, i, j) for i, j in zip(edges, edges[1:])]
    off = -sum(ev(q[2], R(1)) for q in out)/2
    aux = []
    for t, y, A, c, n, e, o, v in out:
        A = mid(A+off)
        off = ev(A, R(1))
        aux.append((v, A, t, mid(c+2*O.gamma*A*n), y, mid(o-A), e))

    if poles:
        central = next(i for i, (l, h) in enumerate(zip(edges, edges[1:])) if l < 0 < h)
        v, A, t, f, y, o, e = aux[central]
        L = mid(O.d**2-sr*y*y)
        root = C(0, (L[0]/L[2]).sqrt())
        for _ in range(13):
            root = (root-ev(L, root)/ev(L.derivative(), root)).mid()
        pole = ev(e+sr.sqrt()*o, root).mid()
        U = pole.real
        V = -2*pole.imag/(sr*r.sqrt())
        beta = t[1]*root.real
        rho = t[1]*root.imag/r.sqrt()
    else:
        U = O.m*O.omega[6]
        V = R(0)
        beta = R(0)
        rho = R(1)
    vals = [U, V, beta, rho]

    models = []
    for i, (v, A, t, f, y, o, e) in enumerate(aux):
        h = t[1]
        L = mid(O.d**2-sr*y*y)
        F = mid(2*(O.d*o-y*(e-U))*y.derivative())
        if poles:
            if i == central:
                a, b = -2*root.real, root.real**2 + root.imag**2
                H = remdiv(L, a, b)
                num = F - V*root.imag*r.sqrt()*H
                lead = mid(remdiv(num, a, b)/H)
            else:
                lead = mid(F/L - V*rho*h*r/((t-beta)**2+r*rho**2))
            score = mid(f + lead - V*rho*h*r/((1+beta*t)**2+r*rho**2*t*t))
        else:
            score = mid(f+F/L)
        models.append([v, A, score.integral()])
    return vals, models


def initialize(j):
    order = init(j)[1]
    ctx.dps = 600
    ctx.cap = order
    return NewLevel(0)


def sample(base, j, i):
    """Store the series at grid value x as integers with 1800 fractional bits."""
    _, order, step, offset, edges = init(j)
    x = R(i + 1 - offset) / 2**step
    center, width = (R(0), R(1)/32) if j < 2 else (R(3)/2**(8-j), R(1)/2**(8-j))
    scalar, models = level(base, center + width*x, edges, j < 2)
    unit = R(2)**1800

    def scaled(y):
        return int((y.mid()*unit).mid().floor().unique_fmpz())

    return [list(map(scaled, scalar))] + [
        [scaled(v[k]) for k in range(order)] for arc in models for v in arc
    ]


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def interpolate(j, data):
    """Recover height coefficients for each term of the angular series."""
    n, _, step, offset, _ = init(j)
    den, weights = weight(n, offset)
    out = []
    for q in range(len(data[0])):
        matrix = weights*fmpz_mat([v[q] for v in data])
        table = []
        for i in range(n):
            bits = max(0, 1230-68*i) if j == 0 else (370 if j == 1 else 340)
            delta = step*i + bits - 1800
            d = den << max(0, -delta)

            def rounded(k):
                m = int(matrix[i, k]) << max(0, delta)
                return ((m+d//2)//d) << (2240-bits)

            row = [rounded(k) for k in range(matrix.ncols())]
            table.append(trim(row) if q else row)
        out.append(trim(table) if q else table)
    return out


def proposals(j):
    n = init(j)[0]
    base = initialize(j)
    data = []
    for i in range(n):
        data.append(sample(base, j, i))
        if i % 20 == 0:
            print(f"Grid {j}, sample {i+1} of {n}", flush=True)
    return interpolate(j, data)


def plus(a, b, k=1):
    return [x+k*y for x, y in zip_longest(a, b, fillvalue=0)]


def at(polys, x):
    return [sum(a*x**i for i, a in enumerate(p)) for p in polys]


def add_constant(rows, offset):
    rows.extend([] for _ in range(len(offset)-len(rows)))
    for p, n in zip(rows, offset):
        if not p:
            p.append(0)
        p[0] += n


def match(groups, prune):
    """Match shared endpoints and normalize the three integration constants."""
    middle = next(i for i, (l, r, *_) in enumerate(groups) if l < 0 < r)
    for col in (2, 3, 4):
        arcs = [g[col] for g in groups]
        for l, r in zip(arcs, arcs[1:]):
            add_constant(r, plus(at(l, 1), at(r, -1), -1))
        if col == 2:
            correction = plus([S], at(arcs[middle], 0), -1)
        elif col == 3:
            correction = [-v//2 for v in plus(at(arcs[0], -1), at(arcs[-1], 1))]
        else:
            correction = [-v for v in at(arcs[0], -1)]
        for rows in arcs:
            add_constant(rows, correction)
            if prune:
                for p in rows:
                    trim(p)
                trim(rows)


def precision(j):
    return 286-12*max(0, j-2)


def normalize(j, table, aux=None):
    if j == 1:
        table = [u[:13]+t[13:] for t, u in zip(table, aux)]
    keys = [trim(list(col)) for col in zip(*table[0])]
    edges = init(j)[-1]
    groups = list(zip(edges, edges[1:], table[1::3], table[2::3], table[3::3]))
    match(groups, False)
    for _, _, *columns in groups:
        for rows in columns:
            for i, p in enumerate(rows):
                bits = max(precision(j), 1130-69*i) if j == 1 else precision(j)
                k = 2240-bits
                p[:] = trim([((x+(1 << (k-1))) >> k) << k for x in p])
            trim(rows)
    match(groups, True)
    return keys, groups


# Regenerate the literal input text. The shift is common to a whole row.
# The arc and dense variants insert small integers in low binary digits
# during elaboration, preserving the values at 0 and at both endpoints.
def row(p):
    g = math.gcd(*p)
    if not g:
        return "[]"
    k = (g & -g).bit_length()-1
    codes = [2*abs(a >> k)-(a < 0) for a in p]
    lines = [",".join(str(z) for z in codes[i:i+4]) for i in range(0, len(codes), 4)]
    return f"oval_row%[{k}|" + ",\n    ".join(lines) + "]"


def rows(v):
    return "[\n  " + ",\n  ".join(row(p) for p in v) + "\n  ]"


def slab(j, keys):
    c, d = (0, 32) if j < 2 else (3, 1 << (8-j))
    b, V, beta, rho = map(row, keys)
    return (f"def s : Slab where\n  center := {c}/{d}\n  slope := 1/{d}\n"
            f"  b := {b}\n  V := {V}\n  β := {beta}\n  ρ := {rho}\n")


def literal_panel(g):
    lo, hi, v, a, f = g
    return (f"def v : Full77.Level.Rows := {rows(v)}\n"
            f"def a : Full77.Level.Rows := {rows(a)}\n"
            f"def F : Full77.Level.Rows := {rows(f)}\n"
            f"def p : Panel := ⟨{lo}/128,{hi}/128,v,a,F⟩\n")


def edge(arcs, i):
    if i == 0:
        g, x, t = arcs[0], -1, arcs[0][0]
    else:
        g, x, t = arcs[i-1], 1, arcs[i-1][1]
    v, a, f = (row(trim(at(p, x))) for p in g[2:])
    return f"def e{i} : Edge :=\n  ⟨{t}/128,{v},\n    {a},\n    {f}⟩\n"


def compare(path, source, first, last, expected):
    actual = source[source.index(first):source.index(last)]
    if expected != actual:
        i = next((i for i, (x, y) in enumerate(zip(actual, expected)) if x != y),
                 min(len(actual), len(expected)))
        line = source[:source.index(first)+i].count("\n")+1
        raise ValueError(f"{path.name} differs on line {line}")


def check_inputs(j, keys, arcs):
    path = proof/f"Band{j}.lean"
    text = path.read_text(encoding="utf8")
    expected = slab(j, keys) + "".join(edge(arcs, i) for i in range(len(arcs)+1))
    compare(path, text, "def s : Slab where", "theorem margin_ok", expected)
    count = 0
    for i, g in enumerate(arcs):
        path = proof/f"Band{j}Arc{i:02}.lean"
        text = path.read_text(encoding="utf8")
        layout = re.search(r"private def test : Run := ⟨⟨\d+,\d+,(\d+),", text)
        if layout is None:
            raise ValueError(f"Cannot read {path.name} layout")
        bits = int(layout.group(1))
        dense = j > 1 and bits-precision(j) >= 52
        tag = f"oval_dense%[{2240-bits}|" if dense else "oval_arc%["
        expected = literal_panel(g).replace("oval_row%[", tag)
        expected = expected.replace("def ", "private noncomputable def ")
        compare(path, text, "private noncomputable def v :", "private def test :", expected)
        count += sum(len(p) for col in g[2:] for p in col)
    print(f"Band {j} matches, {len(arcs)} panels, {count} bivariate entries.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.add_argument("--band", type=int, choices=range(1, 7))
    args = parser.parse_args()
    bands = [args.band] if args.band is not None else range(1, 7)
    for j in bands:
        aux = proposals(0) if j == 1 else None
        check_inputs(j, *normalize(j, proposals(j), aux))


if __name__ == "__main__":
    main()
