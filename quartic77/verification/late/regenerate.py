"""Recreate the dyadic peak-period witnesses. Lean checks all residuals.

The arc and wall algorithms adapt quartic75/development/Exterior75 and Late75.
"""
import argparse
from pathlib import Path
import sys

from flint import arb, arb_poly as P, arb_series as S, ctx

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "formal" / "lean" / "Quartic77" / "Exterior"
sys.path.insert(0, str(HERE.parent))
from params import parameters
from contours20 import model
from disks20 import _root

# Series capacity, residual tolerance exponent and sign margin exponent.
PROFILES = ((112, 102, 82), (112, 102, 82), (152, 102, 82),
            (152, 112, 92), (152, 126, 106), (250, 191, 171))
GRID = 2**1200


def rad10(n):
    return arb(10)**(-n)


def abssum(poly):
    return sum(map(abs, poly.coeffs()), arb(0)).upper()


def dyadic(x, bits=1030):
    """Round a proposal to a prescribed dyadic grid."""
    s = arb(2)**bits
    y = (x.mid()*s+arb(1)/2).floor()/s
    assert y.is_exact()
    return y


def num(x):
    return int((x*GRID).fmpz())


def coeff(x):
    return [num(y) for y in x.coeffs()]


def primitive(x):
    return [0]+[num(y)//(i+1) for i, y in enumerate(x.coeffs())]


def sample(poly, tol):
    bits = -int(float(tol.log()/arb(2).log()))+48
    return P([dyadic(x, bits) for x in poly.coeffs()])


def eval_quad(coefs, z):
    return (coefs[2]*z+coefs[1])*z+coefs[0]


def peval(poly, x):
    p = 0
    for coef in reversed(poly.coeffs()):
        p = x*p+coef
    return p


def wall_model(g, tau, a, b, tol):
    """Subtract a multiple of the height derivative before integrating.

    This removes the pole without logarithms or power series in K on
    the wall. Only the polynomial identity is used to certify the value.
    """
    m, G, Q, K, numer = (g[k] for k in ("m","G","Q","K","num"))
    d = dyadic(g['RR'][3][2])
    N = m*numer-m*m*G*Q.derivative()*K-d*m*(K.derivative()*Q*Q+m*Q.derivative()*Q*K)
    D = m*Q*Q*K
    ctx.cap=300
    mid, dx = (b+a)/2, (b-a)/2
    s = S([mid, dx])
    fh = sample(peval(N, s)/peval(D, s), tol)
    s = P([mid, dx])
    assert abssum(fh*D(s)-N(s)) < tol
    F = fh.integral()
    wall = tau*dx*(F(1)-F(-1))+arb(0, tol)
    assert abs(d) <= 10
    return wall, num(d), primitive(fh)


def level(b, a, s):
    return b-(b-a)*s*s*(3-2*s)


def panel(g, b, a, tau, l, h, symmetric, cap, tol, jtol):
    """Interpolate Q between the turns. Divide U by s*(1-s) before sampling."""
    m, p, q, D = (g[k] for k in ('m', 'p', 'q', 'delta'))
    x0, dx = (h+l)/2, (h-l)/2
    ctx.cap=cap
    s = S([x0, dx])
    t = s*(1-s)
    z = level(b, a, s)
    J = ((z/b).log()*m).exp()
    k = tau/J
    v = ((q*(1-z)-1-k)/(D*t*t)).sqrt()
    w = ((1-p+p*z+k)/D).sqrt()
    u0 = eval_quad(g['E2'], z)*t*v
    u1 = 2*u0 if symmetric else u0+eval_quad(g['E1'], z)*w
    f = 6*dx*(b-a)*t*J*u1/(z*z)
    J = sample(J, jtol)
    v, w, f = (sample(y, tol) for y in (v, w, f))
    if not (2*v[0]-abssum(v)>arb('.001') and abssum(v)<100 and
            2*w[0]-abssum(w)>arb('.01') and abssum(w)<2):
        return None
    s = P([x0, dx])
    t = s*(1-s)
    z = level(b, a, s)
    jres = z*J.derivative()+6*m*dx*(b-a)*t*J
    ures = J*(D*t*t*v*v-q*(1-z)+1)+tau
    wres = J*(D*w*w-1+p-p*z)-tau
    u0 = g['E2'](z)*t*v
    u1 = 2*u0 if symmetric else u0+g['E1'](z)*w
    fres = z*z*f-6*dx*(b-a)*t*J*u1
    if not (abssum(jres)<jtol and abssum(ures)<tol and
            abssum(wres)<tol and abssum(fres)<tol):
        return None
    F = f.integral()
    wit = dict(h=num(h), j=coeff(J), v=coeff(v), w=coeff(w), f=primitive(f))
    return J(-1), J(1), F(1)-F(-1), wit


def panels(g, b, a, tau, l, h, symmetric, cap, tol, jtol, depth=0):
    """Bisect a panel if any of its polynomial residuals is too large."""
    assert depth<16
    data = panel(g, b, a, tau, l, h, symmetric, cap, tol, jtol)
    if data:
        yield data
    else:
        mid = (l+h)/2
        for lo, hi in [(l, mid), (mid, h)]:
            yield from panels(g, b, a, tau, lo, hi, symmetric, cap, tol, jtol, depth+1)


def propose(g, b, full, cap, digits):
    """Compute both contacts, their positions in the arc coordinate and the sums."""
    m, q, Q, K = (g[k] for k in ('m', 'q', 'Q', 'K'))
    tau = q*(1-b)-1
    eq = lambda t: -K(t)*(Q(t)/b)**m-tau
    l0 = _root(eq, -arb('.4'), g['tm'])
    r0 = _root(eq, g['tm'], g['xm'])
    a0 = _root(lambda z: (q*(1-z)-1)*(z/b)**m-tau, arb('.8'), m*g['A']/(m+1))
    a, l, r = map(dyadic, (a0, l0, r0))
    sr, sl = (dyadic(_root(lambda s: level(b, a, s)-Q(x), 0, 1)) for x in [r, l])
    assert arb('.82')<a<arb('.9038') and arb('.9046')<b<arb('.905')
    assert arb('.04')<sr<sl<arb('.969')
    tol = rad10(digits)
    jtol = tau*tol*rad10(5)
    arcs = []
    marks = []
    head = arb(1)
    total = arb(0)
    count = 0
    for L, H, sym in [(arb(0), sr, True), (sr, sl, full), (sl, arb(1), True)]:
        seq = []
        for left, right, part, wit in panels(g, b, a, tau, L, H, sym, cap, tol, jtol):
            assert abs(left-head)<2*jtol
            head = right
            total += part
            count += 1
            seq.append(wit)
        arcs.append(seq)
        marks.append(head)
    assert count<1000
    Jr, Jl, Ja = marks
    for x, s, J0 in [(l, sl, Jl), (r, sr, Jr)]:
        assert abs(Q(x)-level(b, a, s))<tol
        assert abs(K(x)*J0+tau)<tol*tau/4
    assert abs((q*(1-a)-1)*Ja-tau)<tol*tau/4
    wall, d, pw = wall_model(g, tau, l, r, tol)
    assert (wall+arb(0, tol*10**9)).overlaps(tau*(g['H'](r0)-g['H'](l0)))
    boundary = wall+Jr*g['B'](r)-Jl*g['B'](l)
    value = (-total if full else boundary+total)+arb(0, tol*10**19)
    assert not value.contains(0)
    return dict(sign=1 if value > 0 else -1,
                logB = int((b.log()*10**9-arb(1)/2).floor().fmpz()),
                logT = int((tau.log()*10**9-arb(1)/2).floor().fmpz()),
                b = num(b), a=num(a), l=num(l), r=num(r), sr=num(sr), sl=num(sl),
                c = d, wall=pw, arcs=arcs, digits=digits)


def hx(a):
    return hex(a) if abs(a) >= 10**15 else str(a)


def pol(p):
    """Factor out a common power of two and omit zero trailing coefficients."""
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return '[]'
    e = min((a&(-a)).bit_length()-1 for a in p if a)
    return f"scale (2^{e})\n    ["+",\n    ".join(hx(v//2**e) for v in p)+"]"


def round_primitive(p, m):
    """Round the displayed primitive before recomputing its integral."""
    e = 1200-(10*m//3+49)
    return [((a+2**(e-1))//2**e)*2**e for a in p]


def combine(t):
    if len(t) == 1:
        return t[0]
    k = len(t)//2
    return f'(join {combine(t[:k])} {combine(t[k:])})'


def render(i, side, d):
    """Use a balanced tree of panel sums for each of the three arcs."""
    tag = f'{i}{side}'
    mag = PROFILES[i][2]
    sign = str(d["sign"]) if d["sign"]>0 else '(-1)'
    full = str(i==0).lower()
    m = d['digits']
    head = f"""import Quartic77.Exterior.PKTotal

/-! # Integer period witness {tag} near the {'upper' if i==0 else 'lower'} peak -/
namespace PK77.Cert.P{tag}
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option autoImplicit false
set_option Elab.async false

"""
    pts = {0:"0", GRID:"S"}
    for k in ['b', 'a', 'l', 'r', 'sr', 'sl']:
        name = k+'0'
        pts[d[k]]=name
        head += f'def {name} : ℤ := {hx(d[k])}\n'
    for a, n in zip(d['arcs'], ['jr0', 'jl0', 'j10']):
        val = sum(a[-1]['j'])
        pts[val]=n
        head += f'def {n} : ℤ := {hx(val)}\n'
    h0, h1 = d['logB'], d['logT']
    head += f"""
theorem probe : Probe b0 a0 l0 r0 sr0 sl0 jr0 jl0 j10 {m} := by
  constructor <;> decide +kernel

theorem ht : 0 < tauR b0 := probe.ht

theorem mem : h (ell b0) ∈ Peak77.Scalar.launch {full} ∧ h (ell b0) < 10/100 :=
  mem_of_fit (j:={full}) (heightFit ht (u:={h0}) (v:={h1})
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

private def wallPrim : P := {pol(round_primitive(d["wall"],m))}

def wd : Late77.Cert.WallData := ⟨l0, r0, {hx(d["c"])}, wallPrim⟩

theorem wall_ok : wd.Valid {m} := by constructor <;> decide +kernel
"""
    prev = 0
    prevj = GRID
    for groupno, arc in enumerate(d["arcs"]):
        group = 'ABC'[groupno]
        flag = ['true', full, 'true'][groupno]
        items = []
        total = 0
        for idx, p in enumerate(arc):
            tagp = group+str(idx)
            pr = round_primitive(p['f'], m)
            vals = [p['j'], p['v'], p['w'] if flag=='false' else [], pr]
            for k, v in zip("jvwf", vals):
                head += f'\nprivate def {k+tagp} : P := {pol(v)}\n'
            s = 2*sum(pr[1::2])
            total += s
            r, jr = p['h'], sum(p['j'])
            for n, u in zip([f'r{tagp}', f'b{tagp}'], [r, jr]):
                if u not in pts:
                    head += f'\nprivate def {n} : ℤ := {hx(u)}\n'
                    pts[u]=n
            keys = [pts[u] for u in [prev, r, prevj, jr]]+[k+tagp for k in "jvwf"]
            head += f"""
private def pp{tagp} : ArcData := ⟨{", ".join(keys)}⟩

private theorem valid{tagp} : pp{tagp}.Valid b0 a0 {m} {flag} := by
  constructor <;> decide +kernel

private def val{tagp} : ℤ := {hx(s)}

private theorem calc{tagp} : Wide77.Check.integral pp{tagp}.prim = val{tagp} :=
  by decide +kernel
"""
            items.append(f'(valid{tagp}.one ht calc{tagp})')
            prev, prevj = r, jr
        ends = ["0 sr0 S jr0","sr0 sl0 jr0 jl0","sl0 S jl0 j10"][groupno]
        head += f"""
private def total{group} : ℤ := {hx(total)}

private theorem sum{group} : Sum b0 a0 {m} {flag} {len(arc)} {ends} total{group} := by
  have ht' := {combine(items)}
  exact ht'.replace (by decide +kernel)
"""
    head += f"""
theorem evidence : Evidence {full} b0 a0 l0 r0 sr0 sl0 {m} {mag} {sign} :=
  checked (wd:=wd) (i:={sign}) (mag:={mag}) probe (fun _ => wall_ok)
    sumA sumB sumC (by decide) (by norm_num) (by decide) (by decide +kernel)

end PK77.Cert.P{tag}
"""
    return head.encode("utf-8")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to check the proposed intervals")
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true",
                      help = "compare the entire generated source with each Lean input")
    mode.add_argument("--output", type=Path, metavar="DIR",
                      help = "write new inputs in a new directory")
    args = ap.parse_args()
    if args.output is not None:
        args.output.mkdir(parents=True, exist_ok=False)

    turns = [int(s, 16) for s in (HERE / "turns.txt").read_text().split()]
    assert len(turns) == 2*len(PROFILES)
    ctx.dps = 520
    geom, xi, pressure, _ = parameters()
    g = model(geom, arb(2789), pressure, xi)
    ctx.dps = 430
    for j, turn in enumerate(turns):
        i, side = divmod(j, 2)
        cap, digits, _ = PROFILES[i]
        data = propose(g, arb(turn)/GRID, i == 0, cap, digits)
        source = render(i, side, data)
        name = f"PKRow{i}{side}.lean"
        if args.check:
            # Permit a checkout with Windows line endings.
            expected = (SOURCE / name).read_bytes().replace(b"\r\n", b"\n")
            if source != expected:
                raise ValueError(f"Generated source differs from {name}")
            print(f"{name} matched", flush=True)
        else:
            with (args.output / name).open("xb") as dest:
                dest.write(source)
            print(f"Wrote {name}", flush=True)


if __name__ == "__main__":
    main()
