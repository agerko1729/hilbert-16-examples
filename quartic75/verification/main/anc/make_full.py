"""Reconstruct the seven proposed full-oval tables for the compact archive.

The exact rational correction and numerical proposal are adapted from
regular.py, projective.py, candidate.py and write_tables.py. This script
checks reproducibility of the sources. Lean checks the mathematical claims.
"""
import argparse
from decimal import Decimal
from hashlib import sha256
import json
from math import factorial
from pathlib import Path

BASE = Path(__file__).resolve().parent
BITS, DEGREE, NODES, DIGITS = 2240, 1504, 16, 830
INPUT_HASH = 'b99275ce16424849a980a24f6b13942db20b1b2a5eaa5eac2589d47564884338'
HASHES = {
    '0': 'cbf9228a389f6ac3e1d3c1a12dc53782d7d78840365dabdcdee308bbdfae763c',
    '1': '8d3ca196f1f4b3c070d3a47cd3ff12b162790e8fb508ce6137a258f6290cc081',
    '2': 'a1087ab0ae10385660203f243e15beeb8ac0348f7cc30d6e03d84c7966bf71bf',
    '3': 'd170d09fa5806b60b6a8b28c4ee90a0dcb45c536f84da9c2ff18bfea4f852a24',
    '4': 'b4e1236c54f9dadb6baf71d96124ec855e6be921b021487a45f115abe0f876b9',
    '5': 'c5d47507c6173c1729c3a2aeb8b813ee40669580b1d34db103d88d5e781f67aa',
    '': 'b25d515fa69402f7a300f06981a31cc219e697ccd48c0f2a487bbae62b04e8c8',
}


def load_inputs(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    canonical = json.dumps(data,sort_keys=True,separators=(",",":")).encode()
    if sha256(canonical).hexdigest() != INPUT_HASH:
        raise SystemExit(f"Unexpected coefficient data in {path}")
    return data


def _axis(k, m, a, y):
    """Unsigned correction A(Q) P dR + B(Q) R dP for the shift along P."""
    t = m*(k-1)/(k*(m+1))
    e0, e1, e2 = (m-1)*a[0], m*a[1], (m+fmpq(3, 2))*a[2]
    et = e0 + t*(e1 + t*e2)
    if et == 0:
        raise ValueError("The unit shift requires E(t) nonzero")
    u = y*(m-1)/et
    v = u/(k*(m+1))
    c0, c1 = v*(e1 + t*e2), v*e2
    A = ((m-2)*c0/(2*(m-1)), c1/2)
    B = (-m*c0/(2*(m-1)), -c1/2)
    return u, A, B


def regular(p, q, m, omega, Y):
    """Return uU, uW, r, s for K + eps*(uU*U + uW*W) and omega + eps*dw.

    omega has entries A1[0:3], A2[0:3], G, t0, t1, t3, t5. Y contains
    six multipliers, ending with those for (U,dW) and (W,-dU).
    dw = W*(r[0]+r[1]*Q+r[2]*K)*dU + U*(s[0]+s[1]*Q+s[2]*K)*dW.
    Both K in dw and dK in the original omega use the centered conic.
    All inputs and outputs are exact rationals.
    """
    p, q, m = map(fmpq, (p, q, m))
    if not (1 < p < q and m > 2):
        raise ValueError("Expected 1 < p < q and m > 2")
    if len(omega) != 11 or len(Y) != 6:
        raise ValueError("Expected eleven base coefficients and six multipliers")
    a = list(map(fmpq, omega[:6]))
    y1, y2, y3, y4, y5, y6 = map(fmpq, Y)
    uU, AU, BU = _axis(p, m, a[:3], y5)
    uW, AW, BW = _axis(q, m, a[3:], y6)
    r = [-y2-y3 + BU[0]-AW[0], y3 + BU[1]-AW[1], -y1]
    s = [y2+y3+y4 + AU[0]-BW[0], -y3 + AU[1]-BW[1], y1]
    return uU, uW, r, s


def q(x):
    return fmpq(*Decimal(x).as_integer_ratio())


def mid(s):
    return PS([x.mid() for x in s.coeffs()])


def ev(s, x):
    v = 0
    for a in reversed(s.coeffs()):
        v = v*x+a
    return v


def remdiv(s, a, b):
    """Divide a finite polynomial by X^2+a X+b, returning only the quotient."""
    r = list(s.coeffs())
    for i in range(len(r)-1, 1, -1):
        r[i-1] -= a*r[i]
        r[i-2] -= b*r[i]
    return PS(r[2:])


class Level:
    def __init__(self, data, z):
        P, Q, D, E, M = [q(data["geometry"][name]) for name in ("p","q","d","t","m")]
        self.p, self.q, self.d, self.m = map(R, (P, Q, D, M))
        self.c, self.e = R((1-E**2)/(1+E**2)), R(2*E/(1+E**2))
        uu, uw, rc, sc = regular(P, Q, M, list(map(q, data["omega"])), list(map(q, data["Y"][:6])))
        self.uu, self.uw = R(uu), R(uw)
        self.rc, self.sc = list(map(R, rc)), list(map(R, sc))
        self.gamma = R(data["Y"][6])
        self.omega = list(map(R, data["omega"]))
        self.a = R(data["ordinary_scale"])
        self.Z = R(z)
        x = R(0)
        for _ in range(15):
            u, w = self.c*x+self.e*self.d, self.e*x-self.c*self.d
            a, b = 1-u**2-w**2, 1-self.p*u**2-self.q*w**2
            k1 = -2*(self.p*self.c*u+self.q*self.e*w)
            k2 = -2*(self.p*self.c**2+self.q*self.e**2)
            f1 = -2*x/a + k1/(self.m*b)
            f2 = -2/a - (2*x/a)**2 + (k2/b-(k1/b)**2)/self.m
            x = (x-f1/f2).mid()
        self.U, self.W = u, w
        self.F = a.log()+b.log()/self.m+(self.a*(1+self.Z))**2

    def radius(self, j, k):
        """Newton series for the positive squared radius."""
        v = (R(".0665")/j[0]).mid()
        for _ in range(15):
            a, b = 1-v*j[0], 1-v*k[0]
            v = (v + (self.m*(a.log()-self.F)+b.log())*a*b/(self.m*j[0]*b+k[0]*a)).mid()
        cap = ctx.cap
        ctx.cap = 1
        v = PS([v])
        while ctx.cap < cap:
            ctx.cap = min(2*ctx.cap, cap)
            v = PS(v.coeffs())
            a, b = 1-v*j, 1-v*k
            v = mid(v+(self.m*(a.log()-self.F)+b.log())*a*b/(self.m*j*b+k*a))
        return mid(v.sqrt())

    def panel(self, t0, t1):
        t = PS([t0, t1])
        u0 = self.U*(1-t*t)-2*self.W*t
        w0 = self.W*(1-t*t)+2*self.U*t
        j, k = u0*u0+w0*w0, self.p*u0*u0+self.q*w0*w0
        v = self.radius(j, k)
        u, w = v*u0, v*w0
        x, y = self.c*u+self.e*w, self.c*w-self.e*u
        a, b = 1-j*v*v, 1-k*v*v
        ab = a*b
        aa, al, ah, ba, bl, bh, g, t0_, t1_, t3, t5 = self.omega
        a1, a2 = aa+a*(al+a*ah), ba+a*(bl+a*bh)
        os = a*(ah*w-bh*u)
        ou, ow = os*u-a2, os*w+a1
        du, dw = u.derivative(), w.derivative()
        n0 = ou*du+ow*dw
        r, s = self.rc, self.sc
        omega1 = w*(r[0]+r[1]*a+r[2]*b)*du + u*(s[0]+s[1]*a+s[2]*b)*dw
        det = u0*w0.derivative()-w0*u0.derivative()
        curl = (2*u*(b+self.p*a)*ow-2*w*(b+self.q*a)*ou -
                ab*(u*(2*al+5*ah*a)+w*(2*bl+5*bh*a)))
        gauge_d = mid(self.m*det*curl/(2*ab*(self.m*j*b+k*a)))
        gauge = gauge_d.integral()
        gauge = mid(gauge-ev(gauge, R(-1)))
        shift = (self.uu*u+self.uw*w)/b
        common = mid(2*((omega1-shift*n0)/ab+shift*gauge_d/self.m))
        n = mid(n0/ab)
        tau_e = mid((t0_+g*self.m*b)/ab)
        tau_o = mid(x*(t1_+x*x*(t3+t5*x*x))/ab)
        return t, mid(y), gauge, common, n, tau_e, tau_o, v

    def period(self, edges):
        count = len(edges)-1
        central = next(i for i,(l,r) in enumerate(zip(edges, edges[1:])) if l < 0 < r)
        assert (edges[central]+edges[central+1]).contains(0)
        panels = []
        end = R(0)
        for i in range(count):
            t = R(0) if i==central else (edges[i+1]+edges[i])/2
            p = self.panel(t, (edges[i+1]-edges[i])/2)
            panels.append(p)
            end += ev(p[2], R(1))
        offset = -end/2
        aux = []
        for t,y,gauge,common,n,te,to,v in panels:
            gauge = mid(gauge+offset)
            offset = ev(gauge, R(1))
            hp, hm = mid(te+to-gauge), mid(te-to+gauge)
            aux.append((t,y,hp,hm,mid(common+2*self.gamma*gauge*n),v,gauge))
        t,y,hp,hm,common,v,gauge = aux[central]
        h=t[1]
        L = mid(y+self.d)
        assert L[0] > 0 and L[2] > 0
        root = C(0, (L[0]/L[2]).sqrt())
        for _ in range(8):
            root = (root-ev(L, root)/ev(L.derivative(),root)).mid()
        pole = ev(hp,root).mid()
        U, V = pole.real, -2*pole.imag
        beta, rho = h*root.real, h*root.imag
        models = []
        for i,(t,y,hp,hm,common,v,gauge) in enumerate(aux):
            L = mid(y+self.d)
            h = t[1]
            if i != central:
                lead = mid((hp-U)*y.derivative()/L - V*rho*h/((t-beta)**2+rho**2))
            else:
                # Outer root is measured in the local panel coordinate.
                a,b = -2*root.real, root.real**2+root.imag**2
                H = remdiv(L,a,b)
                num = (hp-U)*y.derivative() - V*root.imag*H
                lead = mid(remdiv(num,a,b)/H)
            score = mid(common+lead-(hm-U)*y.derivative()/(self.d-y)
                        - V*rho*h/((1+beta*t)**2+rho**2*t*t))
            models.append([v, gauge, score.integral()])
        a = (self.Z+1)/2
        return [U,V/a,beta,rho/a], models


GRID = [-128, -70, -39, -14, 14, 56, 128]


def quant(x, bits):
    m,e = map(int,x.mid().man_exp())
    e += bits
    if e >= 0:
        return m << e
    return (m+(1 << (-e-1))) >> -e


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def weights(n):
    s = factorial(n-1)
    cols = []
    for i in range(1,n+1):
        c,d=[1],1
        for j in range(1,n+1):
            if j==i:
                continue
            d*=i-j
            c=[a-j*b for a,b in zip([0]+c,c+[0])]
        assert s % d == 0
        cols.append([v*(s//d) for v in c])
    return s,list(zip(*cols))


def interpolate(X,w,den):
    """Return outer rows in increasing w-degree. Each row stores local
    angular coefficients in increasing degree, in units of 2^-bits."""
    n=max(map(len,X))
    X=list(zip(*(r+[0]*(n-len(r)) for r in X)))
    return trim([trim([(sum(a*b for a,b in zip(k,y))+den//2)//den for y in X]) for k in w])


def nodes(data):
    global R, C, PS, ctx, fmpq
    import flint
    from flint import arb as R, acb as C, arb_series as PS, ctx, fmpq
    print(f"python-flint {flint.__version__}, FLINT {getattr(flint, '__FLINT_VERSION__', '?')}", flush=True)
    ctx.dps, ctx.cap = DIGITS, DEGREE
    for i in range(1, NODES+1):
        params, panels = Level(data, 2*R(i).sqrt()-1).period([R(e)/GRID[-1] for e in GRID])
        entries = [[quant(v, BITS+120)] for v in params]
        for triple in panels:
            entries.extend(trim([quant(v, BITS+120) for v in ps.coeffs()]) for ps in triple)
        print(f"Computed node {i}/{NODES}", flush=True)
        yield entries


def models(data):
    den, ww = weights(NODES)
    names = ["b","V","beta","rho"]
    names.extend(k+str(i) for i in range(len(GRID)-1) for k in ("lam","A","F"))
    out = [interpolate(x,ww,den << 120) for x in zip(*nodes(data))]
    return dict(grid=GRID,models=dict(zip(names,out)))


def encode(row):
    entries = ("  " + hex(2*i if i>=0 else -2*i-1) for i in row)
    return "full_row%[\n" + ",\n".join(entries) + "]"


def render(data, label):
    ns = "Full75.Tab"+label
    body = ["import Quartic75.Full.FOReadRow","import Quartic75.Full.FOTable", "",
            "/-! # Proposed coefficients of the full-oval integral -/",
            "namespace "+ns,
            "set_option autoImplicit false",
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 4000000",""]
    if label:
        i=int(label)
        body += ["def lo : ℤ := "+str(data["grid"][i]),
                 "def hi : ℤ := "+str(data["grid"][i+1]),""]
        fields={"L":"lam","A":"A","F":"F"}
    else:
        fields={"b":"b","V":"V","ρ":"rho","β":"beta"}
    for nm,key in fields.items():
        rows=data["models"][key+label]
        rnames=[]
        for j,row in enumerate(rows):
            rname=nm+str(j)
            body+=["private def "+rname+" : MidChord.Poly.P :=\n  "+encode(row)]
            rnames.append(rname)
        body+=["def "+nm+" : Level.Rows := ["+",".join(rnames)+"]",""]
    if label:
        body += ["def box : Table.Box := ⟨lo,hi,L,A,F⟩"]
    else:
        body += ["def label : Table.Label := ⟨b,V,ρ,β⟩"]
    body += ["","end "+ns,""]
    return "\n".join(body).encode("utf-8")


def filename(k):
    return "FOTab"+(k or "Label")+".lean"


def digest(k, content):
    got = sha256(content).hexdigest()
    if got != HASHES[k]:
        raise SystemExit(f"{filename(k)} checksum mismatch. Expected {HASHES[k]}, got {got}.")
    return got


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--coefficients",type=Path,default=BASE/"coefficients.json")
    ap.add_argument("--dir",type=Path,default=BASE/"lean"/"Quartic75"/"Full",
                    help="destination of the seven .lean files")
    ap.add_argument("--check",action="store_true",help="verify existing table hashes only")
    args = ap.parse_args()
    files = {k:args.dir/filename(k) for k in HASHES}
    missing = []
    for k,p in files.items():
        if not p.exists():
            missing.append(k)
        else:
            digest(k,p.read_bytes())
    if missing and args.check:
        raise SystemExit("Missing files: " + ", ".join(filename(k) for k in missing))
    if missing:
        data = models(load_inputs(args.coefficients))
        output = {k:render(data,k) for k in HASHES}
        for k,buf in output.items():
            digest(k,buf)
        args.dir.mkdir(parents=True,exist_ok=True)
        for k in missing:
            with files[k].open("xb") as out:
                out.write(output[k])
    for k,p in files.items():
        print(digest(k,p.read_bytes()),p.name)
    print("Verified all seven full-oval tables.")


if __name__ == "__main__":
    main()
