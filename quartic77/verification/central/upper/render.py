"""Render Lean sources after subdivision into wall and contour intervals."""

from math import sqrt, ceil
import math
from flint import arb
from arcs import D, Q, K, rt, xp, xm, rnd, num, V, smooth


def parse(row):
    """Write a row of coefficients, each with a sign bit and an eight-bit length."""
    q = 0
    for c in reversed(row):
        v = abs(c) * 2 + int(c < 0)
        b = v.bit_length()
        assert b < 256
        q = ((q << b | v) << 8) | b
    return q << 8 | len(row)


def string(rows):
    return "table [\n" + ",\n".join("  0x%x" % parse(r) for r in rows) + "]"


def packet(hs, gain):
    return "⟨%d,\n" % gain + ",\n".join(string(hs[i]) for i in [2, 3, 0, 1, 4, 5]) + "⟩"


def emit(data, write):
    a, b, n, bits, r, ws, lt, wr, wl, pred = data
    namespace = "Low77.Arc.Cell.A%d" % a
    N = 6
    region = "%s %d %d" % ("true" if r else "false", n, bits)
    for i in range(0, len(ws), N):
        fname = "A%dP%d" % (a, i // N)
        txt = f"""import Quartic77.Upper.Chord.ArcDigits

/-! # Panels for wall coordinates from {a} to {b}, in units of 2⁻²² -/
namespace {namespace}
set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
        for j, (hs, g, _) in enumerate(ws[i : i + N], i):
            txt += f"def w{j} : Packet := {packet(hs, g)}\n\n"
            txt += f"theorem ok{j} : w{j}.ok {region} := by decide +kernel\n\n"
        if a > 360000:
            txt = txt.replace(
                "import Quartic77.Upper.Chord.ArcDigits", "import Quartic77.Upper.Chord.ArcFast"
            )
            txt = txt.replace(":= by decide +kernel", ":= by apply Packet.reduce; decide +kernel")
        write(fname, txt + f"end {namespace}\n")


def logs(x):
    ns = [Q(x), rt + x, rt - x, xp - x]
    vs = [rnd((k.log() * 10**80).mid()) for k in ns]
    return "⟨" + ",".join("(" + str(v) + ")" for v in vs) + "⟩"


def anchor(data, write):
    a, b, n, bits, r, ws, lt, wr, wl, pred = data
    ns = "Low77.Arc.Cell.A%d" % a
    prefix = "Quartic77.Upper.Chord.Cells.A%dP" % a
    N = 6
    imports = ["import Quartic77.Upper.Chord.ArcCell"] + [
        "import " + prefix + str(i // N) for i in range(0, len(ws), N)
    ]
    word = lambda h: f"parse 0x{parse(h):x}"
    code = "\n".join(imports)
    code += f"""

/-! # Combined test on the interval with left coordinate {a}/2²² -/
namespace {ns}
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def d : Low77.Arc.Data where
  l := {a}
  r := {b}
  n := {n}
  b := {bits}
  high := {"true" if r else "false"}
  packets := [{",".join(f"w{i}" for i in range(len(ws)))}]
  L := {word(lt)}
  CR := {word(wr)}
  CL := {word(wl)}
  logsR := {logs(arb(a + b) / (2 * D))}
  logsL := {logs(arb(lt[0]) / 2**n)}

private theorem valid : d.ok := by decide +kernel

theorem ready : d.Ready := by
  refine ⟨valid,?_⟩
  rw [show d.packets = [{",".join(f"w{i}" for i in range(len(ws)))}] from rfl]
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨{",".join(f"ok{i}" for i in range(len(ws)))}⟩

end {ns}
"""
    write("A%dX" % a, code)


def val(v, z):
    s = 0
    for c in reversed(v):
        s = s * z + c
    return s


def charge(data):
    """Unscaled error allowance for the contour, primitive and wall enclosures."""
    a, b, n, bt, r, ws, lt, wr, wl, h = data
    e = 1
    for _, g, _ in ws:
        e = (e + 50) * 2**g + 1
    return 4 * 10 ** (7 if r else 13) * e * len(ws) + 3 * 10**6 * (300002 + 2 * e) + 10**10


def evalp(data, u):
    a, b, n = data[:3]
    return val(data[-1], (2 * u - a - b) / (b - a)) / 2**n


def ray(v, a, b, c):
    w = [0]
    C = 1
    for i, k in enumerate(reversed(v), 1):
        C *= c
        w = [
            x * a + y * b + C * k * math.comb(i, j)
            for j, (x, y) in enumerate(zip(w + [0], [0] + w))
        ]
    return min(w) >= 0


def check(data, i, v, l, r):
    """Test the Bernstein coefficient signs of the proposed bound on [l,r]."""
    a, b, n, bt = data[:4]
    h = [(1 if i else -1) * 10**36 * 2**bt * s for s in data[-1]]
    h[0] -= (v * 2**bt + charge(data) * 10**36) * 2**n
    return ray(h, 2 * l - b - a, 2 * r - b - a, b - a)


def pocket(data):
    """Locate a change of derivative sign and find an interval that dominates it."""
    a, b, n, bt = data[:4]
    sign = evalp(data, a) > 0
    if sign == (evalp(data, b) > 0):
        return
    l, r = a, b
    while l + 1 < r:
        m = (l + r) // 2
        if (evalp(data, m) > 0) == sign:
            l = m
        else:
            r = m
    x = l if abs(evalp(data, l)) < abs(evalp(data, r)) else r
    slope = abs(evalp(data, x + 1) - evalp(data, x - 1)) / 2
    err = charge(data) / 2**bt / slope
    radius = min(100, max(6, math.ceil(4 * err)))
    factor = 3
    vmin = math.ceil(10**36 * factor * radius * slope)
    # round to integer multiple of 10^k
    vmin = round(vmin, 2 - len(str(vmin)))
    t, u, l, r = x - 10 * radius, x - 5 * radius, x - radius, x + radius
    assert t > a and r < b, (a, b, t, r)
    assert check(data, sign, 2, a, l), ("bad left sign", err, radius)
    assert check(data, sign, vmin, t, u), ("bad reserve", err, radius)
    assert check(data, sign, -vmin // 2, l, r), ("bad protection", err, radius)
    assert check(data, not sign, 2, r, b), ("bad right sign", err, radius)
    return [sign, vmin, t, u, l, r]


def bounds(data, v):
    a, b = data[:2]
    sign = evalp(data, a) > 0
    if v is None:
        assert check(data, sign, 2, a, b), ("sign failure", a / D, b / D)
        return [("whole", sign, 2, a, b)]
    sign, q, t, u, l, r = v
    return [
        ("head", sign, 2, a, l),
        ("reserve", sign, q, t, u),
        ("body", sign, -q // 2, l, r),
        ("tail", not sign, 2, r, b),
    ]


def output(data, tests, write):
    a = data[0]
    text = f"""import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A{a}X

/-! # Signed bounds on the interval with left coordinate {a}/2²² -/
namespace Low77.Arc.Cell.A{a}
set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""
    for s, i, q, l, r in tests:
        text += f"theorem {s} : test {str(i).lower()} ({q}) {l} {r} :=\n  ready.ranges (by decide +kernel)\n\n"
    write("A%dS" % a, text + "end Low77.Arc.Cell.A" + str(a) + "\n")


def merge(terms, parts, write):
    def mark(t):
        x = arb(t) / D
        return "⟨%d,%d⟩" % (rnd(Q(x).log() * 10**10), rnd(K(x).log() * 10**10))

    prefix = "Quartic77.Upper.Chord."
    layout = """import Quartic77.Upper.Chord.SplitCount

/-! # The subdivision of the wall and the seven reference brackets -/
namespace Low77.Arc
noncomputable section
"""
    start = terms[0][0]
    for i, (p, q, t, u, l, r) in enumerate(parts):
        st = f"{t} {u} {l} {r}"
        layout += f"""
theorem grid{i} : Grid {st} := Grid.checked
  (m:={mark(t)}) (n:={mark(u)}) (o:={mark(l)}) (a:={mark(r)}) (by decide +kernel)
def block{i} := Pocket {str(p).lower()} {start} {st} {q // 2}
"""
        start = r
    layout += (
        """
def block8 := test false 2 """
        + str(start)
        + """ 4194304

theorem eight (j : Bool)
    (b₀ : block0) (b₁ : block1) (b₂ : block2) (b₃ : block3) (b₄ : block4)
    (b₅ : block5) (b₆ : block6) (b₇ : block7) (b₈ : block8) :
    (Center77.Upper.zeros (Center77.Upper.actual j) Exact.middle).encard ≤ 7 := by
  have a := Pocket.initial b₀ j
"""
    )
    for i, (ni, c) in enumerate(zip("₁₂₃₄₅₆₇", "bcdefgh")):
        layout += f"  have {c} := Pocket.step b{ni} j (i:={6 - i}) (by decide +kernel)\n"
    layout += """  have k := finish grid7.D' b₈ j
  exact count_middle ((((((((a.add b).add c).add d).add e).add f).add g).add h).add k)

end
end Low77.Arc
"""
    write("../Layout", layout)

    def combine(ns):
        x = ns[0]
        for term in ns[1:]:
            x = f"(test.glue {x} {term})"
        return x

    def region(i, nodes, special=None):
        imports = ["import " + prefix + "Layout"]
        imports += ["import " + prefix + "Cells.A%dS" % n for n, _ in nodes]
        if special is None:
            imports += ["import " + prefix + "TailCover"]
        out = (
            "\n".join(imports)
            + f"""

/-! # Joining the bounds in subdivision {i + 1} -/
namespace Low77.Arc
noncomputable section

theorem region{i} : block{i} :=\n"""
        )
        seq = ["Cell.A%d.%s" % (n, label) for n, label in nodes]
        if special is None:
            out += "  " + combine(seq + ["Low77.Last.last"]) + "\n"
        else:
            out += f"""  ⟨by decide,by decide,grid{i},
    {combine(seq)},
    Cell.A{special}.reserve,Cell.A{special}.body⟩\n"""
        out += "\nend\nend Low77.Arc\n"
        write(f"../Region{i}", out)

    i = 0
    nodes = []
    for a, b, d in terms:
        if len(d) == 1:
            nodes.append((a, "whole"))
        else:
            nodes.append((a, "head"))
            region(i, nodes, a)
            nodes = [(a, "tail")]
            i += 1
    assert i == 8
    region(8, nodes)
    write(
        "../Count",
        "\n".join(f"import {prefix}Region{i}" for i in range(9))
        + """

/-! # The upper bound for the two divided central return maps -/
namespace Center77.Upper
open Low77.Arc in
theorem count (j : Bool) : {h ∈ Scalar.launch | ret j h = h}.encard ≤ 21 :=
  count_from_middle j (eight j region0 region1 region2 region3 region4 region5 region6 region7 region8)

end Center77.Upper
""",
    )


def tail(last, write):
    """Use the explicit primitive in place of polynomial panels beyond x = 0.904."""
    l = 904 * 10**9
    top = 932940742316
    m = lambda r: 2 + ceil(float(smooth(num(r) / 10**12)))
    code = """import Quartic77.Upper.Chord.TailMark
import Quartic77.Upper.Chord.ArcScore

/-! # The intervals reaching the wall pole -/
namespace Low77.Last
open Set
noncomputable section
"""
    n = 0
    while l < top:
        s = ceil(1e6 * sqrt((0.919679 - (l / 1e12) ** 2 - 0.013043) / 9.35466))
        val = float(V(num(s) / 10**6)) + 30
        a, b = l, top + 1
        while b > a + 1:
            c = (a + b) // 2
            if m(c) - 1350 + 190 - 270000 + val <= -2:
                a = c
            else:
                b = c
        assert a > l
        code += f"""
private theorem t{n} : test {l} {a} :=
  bound (s:={s}) (m:={m(a)})
    (logs:={logs(num(a) / 10**12)})
    (by decide +kernel)
"""
        n += 1
        l = a
    expr = f"t{n - 1}"
    for j in range(n - 2, -1, -1):
        expr = f"(join t{j} {expr})"
    code += f"""
theorem cover : test bottom pole0 :=
  {expr}

theorem EndBand.exclude {{F : ℝ}} (h : EndBand F) : Exact.S F ≤ -1 := by
  rcases le_total (x true F) (aQ pole0 : ℝ) with hr | hr
  · have hl := h.left_wall
      (l:={logs(xm)})
      (by decide +kernel) (by decide +kernel)
    exact cover h hl (by norm_num [aQ,bottom];linarith only [h.right]) hr
  · exact last_case h hr

theorem last : Arc.test false 2 {last} 4194304 := by
  intro F hf hx
  have hl : EndBand F := ⟨hf,by
    have ha := hx.1
    norm_num [Arc.Data.edge] at ha
    linarith only [ha]⟩
  norm_num [Arc.sign]
  linarith only [hl.exclude]

end
end Low77.Last
"""
    write("../TailCover", code)


def wide(write):
    """Use the existing transport recurrence on a larger neighborhood."""
    from decimal import Decimal, localcontext
    import json
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    import chord

    with localcontext() as ctx:
        ctx.prec = 425
        g = {
            k: Decimal(v) / 10**410
            for k, v in json.loads((chord.HERE / "input.json").read_text(encoding="utf-8")).items()
        }
        w = g["w0"]
        g.update(c=(1 - w * w) / (1 + w * w), e=2 * w / (1 + w * w))
        p = chord.primitive(g, 74)
        write("../WData", wide_rows(p, chord.fmt))


def wide_rows(p, fmt):
    head = """import Quartic77.Model.Data

/-! # Primitive on the extended chord rectangle

Coefficients are in units 10⁻³⁸⁰ at powers of 32 (x − ξ) and 100 (y + d).
-/

namespace Quartic77.Chord.Wide
"""
    out = [head]
    for k in range(38):
        vals = [fmt(p[j, k] / (32**j * 100**k)) for j in range(75 - 2 * k)]
        out.append(f"def row{k} : List ℤ :=\n  [" + ",\n   ".join(vals) + "]\n")
    rows = ", ".join("row" + str(i) for i in range(38))
    out.append(f"def primitive : Bi :=\n  [{rows}]")
    out.append("""
def boxes : Slot → Box
  | .x => ⟨[[Proposal.xi,3125*10^375]],2⟩
  | .y => ⟨[[-Proposal.d],[10^378]],2⟩
  | i => Box.const (digits i)

def px : Box := Box.ofData (Bi.scale 32 (Bi.dx primitive))
def py : Box := Box.ofData (Bi.scale 100 (Bi.dy primitive))
def residual : Box :=
  (((Word.X.boxes boxes).prod px).minus
    ((Word.Y.boxes boxes).prod py)).minus (Word.F.boxes boxes)

end Quartic77.Chord.Wide
""")
    return "\n".join(out)
