"""Reproduce the polynomial primitive for the ten pairs of short chords.

Use --check to compare with Quartic77/Model/Proposal.lean, or --out FILE
to create a new copy. The calculation only needs the standard library.
The decimal seeds for p, q and t0 suffice here. Lean checks the bounds
on their calibrated values and the residual of the transport equation.
"""
import argparse
from decimal import Decimal, localcontext
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "formal" / "lean" / "Quartic77" / "Model" / "Proposal.lean"


class P(dict):
    """Sparse polynomials indexed by the two nonnegative powers."""

    def __missing__(self, key):
        return Decimal(0)

    def __add__(self, other):
        if not isinstance(other, P):
            other = P({(0, 0): Decimal(other)})
        result = P(self)
        for key, value in other.items():
            result[key] += value
        return result

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, P):
            return P((key, v*other) for key, v in self.items())
        result = P()
        for (i, j), v in self.items():
            for (r, t), u in other.items():
                result[i+r, j+t] += v*u
        return result

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return (-1)*self + other

    def __neg__(self):
        return self * (-1)

    def dx(self):
        return P(((i-1, j), i*v) for (i, j), v in self.items() if i > 0)

    def dy(self):
        return P(((i, j-1), j*v) for (i, j), v in self.items() if j > 0)


def primitive(g, degree=26):
    """Solve the transport equation through the requested weighted degree."""
    c, e, p, q = g['c'], g['e'], g['p'], g['q']
    m = 2789
    x = P({(1, 0): Decimal(1)}) + g['xi']
    y = P({(0, 1): Decimal(1)}) - g['d']
    U, W = c*x - e*y, e*x + c*y
    K = 1 - p*U*U - q*W*W
    Q = 1 - x*x - y*y
    den = Q*K
    Rx = m*K*Q.dx() + Q*K.dx()
    Ry = m*K*Q.dy() + Q*K.dy()
    A1 = g['a0'] + g['a1']*Q + Q*Q
    A2 = g['a3'] + g['a4']*Q + g['a5']*Q*Q
    wa = -A2 + Q*(W - g['a5']*U)*U + 2*g['g']*p*U
    wb = A1 + Q*(W - g['a5']*U)*W + 2*g['g']*q*W
    wx, wy = c*wa + e*wb, -e*wa + c*wb
    T = g['t0'] + x*(g['t1'] + x*x*(g['t3'] + g['t5']*x*x))
    remaining = m*(den*(wy.dx()-wx.dy()) - wy*den.dx() + wx*den.dy()) - T.dx()*Ry
    remaining += (1-m)*T*(Q.dx()*K.dy() - Q.dy()*K.dx())
    X, Y = den*Ry, -den*Rx
    a, b = X[0, 0], Y[1, 0]

    # The variables x-xi and y+d have weights 1 and 2. The leading
    # operator is a*d/dx + b*(x-xi)*d/dy. At each degree, solve its
    # triangular system, setting even pure powers of x-xi to zero.
    result = P()
    for n in range(1, degree + 1):
        row = P()
        if n % 2:
            for j in range(0, n, 2):
                k = (n-j-1)//2
                row[j+1, k] = (remaining[j, k] - b*(k+1)*row[j-1, k+1])/(a*(j+1))
        else:
            for j in range(n-1, 0, -2):
                k = (n-j-1)//2
                row[j-1, k+1] = (remaining[j, k] - a*(j+1)*row[j+1, k])/(b*(k+1))
        remaining = remaining - X*row.dx() - Y*row.dy()
        result += row
    return result


def fmt(x):
    return str(int((x*10**380).to_integral_value()))


def render():
    g = {key: Decimal(v)/10**410
         for key, v in json.loads((HERE / 'input.json').read_text(encoding='utf-8')).items()}
    w = g['w0']
    g.update(c=(1-w*w)/(1+w*w), e=2*w/(1+w*w))
    coeffs = primitive(g)
    names = 'c e p q a0 a1 a3 a4 a5 g t0 t1 t3 t5 d xi'.split()
    out = ["""import Quartic77.Model.Circuit

/-!
# Proposed primitive for the lower chord

Row k multiplies the kth power of 10^15 (y+d). Within each row
column j multiplies the jth power of 10^8 (x−ξ). All coefficients
are in units 10⁻³⁸⁰. No assumption about their correctness is made.
-/

namespace Quartic77.Chord.Proposal
"""]
    for name in names:
        out.append(f"def {name} : ℤ :=\n  {fmt(g[name])}\n")
    for k in range(14):
        vals = [fmt(coeffs[j, k]*Decimal(10)**(-8*j-15*k)) for j in range(27-2*k)]
        out.append(f"def row{k} : List ℤ :=\n  [" + ",\n   ".join(vals) + "]\n")
    rows = ", ".join("row"+str(i) for i in range(14))
    out.append(f"def primitive : Bi :=\n  [{rows}]")
    out.append("""
def boxes : Slot → Box
  | .x => ⟨[[xi,10^372]],2⟩
  | .y => ⟨[[-d],[10^365]],2⟩""")
    for name in names[:-2]:
        out.append(f"  | .{name} => Box.const {name}")
    out.append("""
def px : Box := Box.ofData (Bi.scale (10^8) (Bi.dx primitive))
def py : Box := Box.ofData (Bi.scale (10^15) (Bi.dy primitive))

def residual : Box :=
  (((Word.X.boxes boxes).prod px).minus
    ((Word.Y.boxes boxes).prod py)).minus (Word.F.boxes boxes)

end Quartic77.Chord.Proposal
""")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--out", type=Path, metavar="FILE")
    args = parser.parse_args()
    with localcontext() as ctx:
        ctx.prec = 540
        output = render()
    if args.check:
        if output != SOURCE.read_text(encoding="utf-8"):
            raise SystemExit("Generated text differs from Proposal.lean")
        print("Matched Proposal.lean.")
    else:
        with args.out.open("xb") as f:
            f.write(output.encode("utf-8"))
        print("Wrote", args.out)


if __name__ == "__main__":
    main()
