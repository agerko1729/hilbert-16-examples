"""Reproduce the integer polynomials checked by the lower exterior proof."""
import argparse
from itertools import zip_longest
import json
from pathlib import Path
import re
import sys

from flint import acb, acb_poly, arb, ctx

HERE = Path(__file__).resolve().parent
EXTERIOR = HERE.parents[1] / "formal" / "lean" / "Quartic77" / "Upper" / "Exterior"
sys.path.insert(0, str(HERE.parent))
from params import parameters
from contours20 import model


def near(z):
    return int((z.real.mid() + arb("0.5")).floor().fmpz())


def newton(u, step):
    for _ in range(45):
        d = step(u)
        u = (u - d).mid()
        if abs(d) < arb(2)**(25-ctx.prec):
            return u
    raise ValueError(f"Newton iteration did not converge at {u}")


class Field:
    def __init__(self):
        ctx.dps = 520
        geom, xi, pressure, _ = parameters()
        m = arb(2789)
        g = model(geom, m, pressure, xi)
        Q, K, E1, E2 = [acb_poly(g[k].coeffs()) for k in ("Q", "K", "E1", "E2")]
        xp, xm, G = [g[k] for k in ("xp", "xm", "G")]
        sl, sr = g["RR"][3][-1], g["RR"][2][-1]
        x = acb_poly([0, 1])
        S = (acb_poly(g["num"].coeffs()) + K[2]*(sl*(xp-x)-sr*(x-xm))*Q*Q)//K
        self.N = S + 2*G*(m-1)*x + 2*sl*m*x*Q
        self.sd, self.g = sl-sr, g
        self.Q, self.K, self.Kp, self.E1, self.E2 = Q, K, K.derivative(), E1, E2
        ctx.prec = 1010

    def frame(self, l):
        """Extend the two turns and the far contact to a complex sampling point."""
        Q, K, m = self.Q, self.K, arb(2789)
        A, p, q, delta, xp, xm = [self.g[k] for k in ("A", "p", "q", "delta", "xp", "xm")]
        Z, k = Q(l), -K(l)

        def kz(z):
            return k*(Z/z)**2789

        def turn(z):
            f = kz(z)
            return (q*(A-z)-f)/(m*f/z-q)

        def hit(t):
            z = Q(t)
            f = kz(z)
            return (K(t)+f)/(self.Kp(t)+2*m*t*f/z)

        r = newton(acb(xm), hit)
        a = newton(Z*(1+(k/(q*(A-Z))).log()/m), turn)
        b = newton(acb(A), turn)
        Y = Q(r)

        def arm(which, v):
            t = (1-v)/2
            c, d = (a, Z-a) if which == 0 else (b, Y-b)
            z = c+d*t*t
            kv = kz(z)
            R = ((q*(A-z)-kv)/(delta*t*t)).sqrt()
            return kv, R, d*self.E2(z)/(delta*z*z*R)

        def mid(lo, hi, v):
            d = Y-Z
            z = Z+d*((lo+hi+(hi-lo)*v)/2)
            f = kz(z)
            u = ((q*(A-z)-f)/delta).sqrt()
            w = ((1-p+p*z+f)/delta).sqrt()
            y = (hi-lo)*d/(4*delta*z*z)
            return f, u, w, y*self.E2(z)/u, y*self.E1(z)/w

        def wall(lo, hi, v):
            s = l+(r-l)*((lo+hi+(hi-lo)*v)/2)
            return ((hi-lo)*(r-l)/2*(self.N(s)/Q(s)**2 + self.sd/(xp-s)),)

        return dict(l=l, r=r, a=a, b=b, Z=Z, Y=Y, arm=arm, mid=mid, wall=wall)

    def mark(self, x):
        z = arb(x)/2**50
        return x, near(self.g["Q"](z).log()*10**9)-1, near((-self.g["K"](z)).log()*10**9)-1

    def check_constants(self):
        values = dict(p=self.g["p"], q=self.g["q"], Z0=self.Q[0], K0=self.K[0],
                      K1=self.K[1], K2=-self.K[2], ep=self.g["xp"], sd=self.sd)
        for prefix, length, poly in (("u", 3, self.E2), ("w", 3, self.E1), ("n", 5, self.N)):
            for i in range(length):
                values[prefix + str(i)] = poly[i]
        encoded = {name: str(near(x*2**190)) for name, x in values.items()}
        data = (EXTERIOR / "SlopeData.lean").read_text(encoding="utf-8")
        found = dict(re.findall(r"^def c(\w+) \(g : Grid\) := pick g \((-?\d+)\)$", data, re.M))
        if found != encoded:
            raise SystemExit("fixed coefficients in SlopeData.lean differ")
        print("checked", len(values), "coefficients in SlopeData.lean", flush=True)


def circle(n):
    return [acb(2*arb(k)/n).exp_pi_i()/8 for k in range(n)]


def taylor(values):
    return [x*(2**(3*i))/len(values) for i, x in enumerate(acb.dft(values))]


def trimmed(xs):
    while xs and not xs[-1]:
        xs.pop()
    return xs


def interpolate(frames, vs, fun, bits, primitives):
    """Sample on two small circles and round each component on its own grid."""
    values = [[fun(f, v) for v in vs] for f in frames]
    result = []
    for i, h in enumerate(bits):
        b = [taylor([r[i] for r in row]) for row in values]
        c = zip(*(taylor(col) for col in zip(*b)))
        ps = trimmed([trimmed([near(x*2**h) for x in row]) for row in c])
        if i in primitives:
            ps = [trimmed([0] + [(x+j//2)//j for j, x in enumerate(r, 1)]) for r in ps]
        result.append((h, ps))
    return result


def generate(field, cell):
    lo, hi = [arb(x)/2**50 for x in cell["interval"]]
    frames = [field.frame((lo+hi+(hi-lo)*u)/2) for u in circle(80)]
    vs, va = circle(72), circle(cell["turn_nodes"])
    n, d, rad, out, mn = cell["precision"]
    kn, rn, on = d+86, rad+mn+30, out+35+2*mn
    s = list(cell["precision"])
    for key in ("l", "r", "a", "b", "Z", "Y"):
        s.append(trimmed([near(2**n*x) for x in taylor([f[key] for f in frames])]))
    arms = [interpolate(frames, va, lambda f, v: f["arm"](i, v), [kn, rn, on], [2])
            for i in (0, 1)]

    def panels(key):
        ends = cell[key]
        for i, j in zip(ends, ends[1:]):
            a, b = arb(i)/2**24, arb(j)/2**24
            def fn(f, v):
                return f[key](a, b, v)
            if key == "mid":
                poly = interpolate(frames, vs, fn, [kn, rn, rn, on, on], [3, 4])
            else:
                poly = interpolate(frames, vs, fn, [on], [0])[0]
            yield i, j, poly

    return dict(x=cell["interval"], s=s, ab=arms, mid=list(panels("mid")), wall=list(panels("wall")))


def report(w):
    def area(p):
        return [2*sum(r[1::2]) for r in p[1]]

    def total(ps):
        return [sum(x) for x in zip_longest(*ps, fillvalue=0)]

    def neg(ps):
        return [-x for x in ps]

    a, b = w["ab"]
    U = total(area(t[2][3]) for t in w["mid"])
    W = total(area(t[2][4]) for t in w["mid"])
    S = total(area(t[2]) for t in w["wall"])
    u = total([S, W, neg(U), neg(area(a[2])), area(b[2])])
    v = total([neg(S), neg(W), neg(U)])
    count = 5 + 2*len(w["wall"]) + 4*len(w["mid"])
    e = w["s"][3] - (count-1).bit_length()
    x, y = w["x"]
    return f"⟨{x},{y},{a[2][0]},{e},\n  {u},\n  {v}⟩"


def encrow(xs):
    a = 0
    for x in reversed(xs):
        d = 2*abs(x) + (x < 0)
        h = d.bit_length()
        a = ((a << h) + d)*256 + h
    return hex(a*256 + len(xs))


def packed(item):
    return f"⟨{item[0]}, table [" + ",\n".join(map(encrow, item[1])) + "]⟩"


def listing(names):
    return "[" + ",".join(names) + "]"


def source(w, name, result):
    lines = [
        "import Quartic77.Upper.Exterior.SlopeResult", "",
        "/-! # Divided lower derivative on contact interval " + name[1:] + " -/",
        "namespace Lower77.Box.Tables." + name,
        "set_option autoImplicit false", "set_option Elab.async false",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 65536"
    ]

    def check(t, clause):
        lines.append(f"private theorem {t}OK : {clause} := by decide +kernel")

    s = w["s"]
    lines.append("\nprivate def shape : Shape := ⟨" + ",".join(map(str, s[:5])) +
                 ",\n" + ",\n".join(map(str, s[5:])) + "⟩")
    check("shape", "shape.Check")
    for ps, key, side in zip(w["ab"], "ab", ["true", "false"]):
        lines.append(f"\nprivate def arm{key} : Arm := ⟨" + ",\n".join(map(packed, ps)) + "⟩")
        check("arm"+key, f"arm{key}.Check shape {side}")

    for lab, short in [("Middle", "mid"), ("Wall", "wall")]:
        names = []
        for j, (lo, hi, ps) in enumerate(w[short]):
            key = f"{short}{j}"
            a = ps if lab == "Middle" else [ps]
            lines.append(f"\nprivate def {key} : {lab} := ⟨⟨{lo},{hi}⟩,\n" +
                         ",\n".join(map(packed, a)) + "⟩")
            check(key, key+".Check shape")
            names.append(key)
        lines.extend([f"\nprivate def {short} : List {lab} := {listing(names)}",
                      f"private theorem {short}OK : ∀ t ∈ {short}, t.Check shape := by",
                      f"  simp only [{short},List.forall_mem_cons]",
                      "  exact ⟨" + ",".join(k+"OK" for k in names) + ",by simp⟩"])
    lines.append("\nprivate def stack : Stack := ⟨shape,arma,armb,mid,wall⟩")
    check("border", "stack.Border")
    lines.extend(["private theorem passes : stack.Pass := ⟨shapeOK,armaOK,armbOK,midOK,wallOK,borderOK⟩",
                  "\ndef report : Result := " + result])
    check("report", "report.Check stack")
    lines.extend(["theorem checked : report.Sound := reportOK.sound passes",
                  "\nend Lower77.Box.Tables." + name])
    return "\n".join(lines) + "\n"


def rows(field, reports, lanes):
    lines = ["import Quartic77.Upper.Exterior.SlopeAtlas",
             "\n/-! # Derivative bounds on successive contact intervals -/",
             "namespace Lower77.Box.Lower", "set_option autoImplicit false",
             "set_option Elab.async false", "set_option maxRecDepth 65536",
             "set_option maxHeartbeats 0"]
    rn = [f"r{i:02}" for i in range(len(reports))]
    qn = [f"q{i}" for i in range(len(lanes))]
    for r, result in zip(rn, reports):
        lines.append(f"\ndef {r} : Result := {result}")
    for j, lane in enumerate(lanes):
        side = "false" if j % 2 else "true"
        lines.append(f"\ndef q{j} : Lane := ⟨{7-j},{side},")
        for x in lane[:5]:
            lines.append("  ⟨" + ",".join(map(str, field.mark(x))) + "⟩,")
        lines.append(f"  {lane[5]}⟩")
    lines.extend(["\ndef atlas : Atlas := ⟨q0.p,q7.d," + listing(rn) + "⟩",
                  "def lanes := " + listing(qn),
                  "\ntheorem localOK : atlas.Check := by decide +kernel"])
    for q in qn:
        lines.append(f"theorem {q}OK : {q}.Check atlas := by decide +kernel")
    lines.append("theorem minorOK : atlas.CheckGate ⟨atlas.first.t,atlas.last.t,false,1⟩ false := by decide +kernel")
    lines.append("\nend Lower77.Box.Lower")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--check", action="store_true", help="compare each source with the Lean tree")
    modes.add_argument("--output", type=Path, help="create a new directory for the proposals")
    parser.add_argument("--cell", type=int, help="generate only the given cell, omitting SlopeRows")
    args = parser.parse_args()
    atlas = json.loads((HERE / "atlas.json").read_text(encoding="utf-8"))
    indices = range(len(atlas["cells"]))
    if args.cell is not None:
        if args.cell not in indices:
            parser.error("cell number outside atlas")
        indices = [args.cell]
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        (args.output / "Tables").mkdir()

    def emit(filename, content):
        if args.check:
            expected = (EXTERIOR / filename).read_text(encoding="utf-8")
            if expected != content:
                for i, (a, b) in enumerate(zip_longest(expected.splitlines(), content.splitlines()), 1):
                    if a != b:
                        raise SystemExit(f"{filename} differs at line {i}")
                raise SystemExit(f"{filename} differs at end of file")
            print("checked", filename, flush=True)
        else:
            (args.output / filename).write_bytes(content.encode("utf-8"))
            print("wrote", filename, flush=True)

    field = Field()
    if args.check:
        field.check_constants()
    reports = []
    for j in indices:
        w = generate(field, atlas["cells"][j])
        name = f"S{j:02}"
        reports.append(report(w))
        emit(f"Tables/{name}.lean", source(w, name, reports[-1]))
    if args.cell is None:
        emit("SlopeRows.lean", rows(field, reports, atlas["lanes"]))


if __name__ == "__main__":
    main()
