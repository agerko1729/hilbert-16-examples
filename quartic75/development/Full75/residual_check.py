"""Independent integer dry run of the angular residual checks.

This computes products and rounding coefficientwise without packing.
Only the accepted Lean proofs certify the results.
"""
import argparse
from functools import lru_cache
from pathlib import Path
import re
import sys
from time import perf_counter
from types import SimpleNamespace

from flint import fmpz_poly as P
sys.path.insert(0, str(Path(__file__).resolve().parent))
from score import read

S = 1 << 2240
B = 1 << 4800
CAP = 1600


@lru_cache(maxsize=24)
def offsets(n):
    p = P([1]*n)
    return p*(B+S//2), p*(B//S)


def rounded(p):
    n = p.length()
    if n > 128:
        n = (n+127)//128*128
    a,b = offsets(n)
    # FLINT integer polynomial division truncates toward zero.
    return (p+a)//S-b


class Model:
    long = 0

    def __init__(self, p, n, mass, err=0):
        self.p = p
        self.n = n
        self.mass = mass
        self.err = err
        assert n >= p.length()

    @staticmethod
    def literal(v, e=0):
        return Model(P([v]),1,abs(v),e)

    @staticmethod
    def constant(v):
        return Model.literal(v*S)

    def __add__(self, b):
        return Model(self.p+b.p, max(self.n,b.n), self.mass+b.mass, self.err+b.err)

    def __radd__(self, n):
        return Model.constant(n)+self

    def __neg__(self):
        return Model(-self.p,self.n,self.mass,self.err)

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,n):
        return Model.constant(n)-self

    def __mul__(self,b):
        h = self.mass*b.mass
        assert 4*h < B
        n = self.n+b.n
        p = rounded(self.p*b.p)
        err = (self.err*(b.mass+b.err)+self.mass*b.err)//S+1+n
        mass = h//S+1+n
        Model.long = max(Model.long,p.length())
        if n>CAP and 4*mass<B and p.length()<=CAP:
            n = CAP
        return Model(p,n,mass,err)

    def __rmul__(self,n):
        return Model.constant(n)*self

    def check(self):
        x = list(map(int,self.p.coeffs()))
        hi = max(map(abs,x),default=0)
        ok = (4*self.mass<B and ((self.n<<250)+self.err)*10**590 <= S and
              all(-(1<<249) <= c < (1<<249) for c in x))
        return ok,hi.bit_length(),self.err.bit_length()


def node(rows, k, dx=False, dy=False):
    if dy:
        rows = [[a*i for a in r] for i,r in enumerate(rows) if i>0]
    if dx:
        rows = [[a*i for i,a in enumerate(r) if i>0] for r in rows]
    p,m = P(),0
    for row in reversed(rows):
        p = p*k+P(row)
        m = m*abs(k)+sum(map(abs,row))
    return Model(p,max(map(len,rows)),m)


def sq(a):
    return a*a


def anchor(c,rows,k):
    v = Model.literal(int(node(rows,k).p[0]))
    vw = Model.literal(int(node(rows,k,dy=True).p[0]))
    t = Model.constant(0)
    j = sq(c.U0*(1-sq(t))-2*c.W0*t)
    h = sq(c.W0*(1-sq(t))+2*c.U0*t)
    J,L = j+h, c.p*j+c.q*h
    Q,K = 1-sq(v)*J, 1-sq(v)*L
    den = c.m*J*K+L*Q
    return (2*v*den*vw+c.scale*c.m*Q*K).check()


def checks(c, data, panel, k):
    w = Model.constant(k)
    lo,hi = data["grid"][panel:panel+2]
    i = Model.literal((hi-lo)*(S//256))
    t = Model.literal((hi+lo)*(S//256))+i*Model(P([0,S]),2,S)
    rows = data["models"]
    v0,A0,F0 = (rows[n+str(panel)] for n in ("lam","A","F"))
    v,vd = node(v0,k),node(v0,k,dx=True)
    A,Ad = node(A0,k),node(A0,k,dx=True)
    Fd = node(F0,k,dx=True)
    b,V,rho,beta = (Model.literal(int(node(rows[n],k).p[0])) for n in ("b","V","rho","beta"))
    B1 = c.U0*(1-sq(t))-2*c.W0*t
    B2 = c.W0*(1-sq(t))+2*c.U0*t
    B1d = (c.U0*t+c.W0)*(0-2*i)
    B2d = (c.U0-c.W0*t)*(2*i)
    J = sq(B1)+sq(B2)
    L = c.p*sq(B1)+c.q*sq(B2)
    Jd = 2*(B1*B1d+B2*B2d)
    Ld = 2*(c.p*B1*B1d+c.q*B2*B2d)
    Q = 1-sq(v)*J
    K = 1-sq(v)*L
    den = c.m*J*K+L*Q
    out = {}
    out["turn"] = (2*den*vd+v*(c.m*Jd*K+Ld*Q)).check()
    if panel==3:
        vw = node(v0,k,dy=True)
        out["anchor"] = anchor(c,v0,k)
        out["anchor_arc"] = (2*v*den*vw+c.scale*c.m*Q*K).check()
    U,W = v*B1, v*B2
    Ud,Wd = vd*B1+v*B1d, vd*B2+v*B2d
    X,Y = c.c*U+c.e*W, c.c*W-c.e*U
    Yd = c.c*Wd-c.e*Ud
    shift = c.uU*U+c.uW*W
    os = Q*(c.a2*W-c.a5*U)
    ou = os*U-(c.a3+c.a4*Q+c.a5*sq(Q))
    ow = os*W+(c.a0+c.a1*Q+c.a2*sq(Q))
    curl = (2*U*(K+c.p*Q)*ow-2*W*(K+c.q*Q)*ou -
            Q*K*(U*(2*c.a1+5*c.a2*Q)+W*(2*c.a4+5*c.a5*Q)))
    out["gauge"] = (2*Q*K*den*Ad-c.m*(B1*B2d-B2*B1d)*curl).check()
    n0 = ou*Ud+ow*Wd
    omega = W*(c.r0+c.r1*Q+c.r2*K)*Ud + U*(c.s0+c.s1*Q+c.s2*K)*Wd
    todd = X*(c.t1+sq(X)*(c.t3+c.t5*sq(X)))
    D = sq(c.d)-sq(Y)
    D1 = sq(t-beta)+w*sq(rho)
    D2 = sq(1+beta*t)+w*sq(rho)*sq(t)
    pole = c.d*(todd-Q*K*A)-Y*(c.t0+c.g*c.m*K-Q*K*b)
    common = K*omega+(c.gamma*A*K-shift)*n0+Q*K*shift*Ad*c.nu
    score = (Q*sq(K)*D*(D1*D2*Fd+i*w*V*rho*(D1+D2)) -
             (2*D*common+2*K*Yd*pole)*D1*D2)
    out["score"] = score.check()
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--boxes",default="012345")
    p.add_argument("--levels",type=int,nargs="+",default=list(range(18)))
    p.add_argument("--input",default="candidate.json.gz")
    p.add_argument("--anchor-only",action="store_true")
    p.add_argument("--field",type=Path,default=Path("FOFieldData.lean"))
    a = p.parse_args()
    assert all(0<=k<=17 for k in a.levels) and set(a.boxes)<=set("012345")
    start = perf_counter()
    data = read(a.input)
    assert data["bits"]==2240 and data["grid"][-1]==128
    fields = re.findall(r"def (\w+) : ℤ :=\s*(-?\d+)",a.field.read_text(encoding="utf-8"))
    c = SimpleNamespace(**{k:Model.literal(int(v),1) for k,v in fields})
    total = {}
    for k in a.levels:
        for panel in ([3] if a.anchor_only else map(int,a.boxes)):
            if a.anchor_only:
                result = {"anchor":anchor(c,data["models"]["lam3"],k)}
            else:
                result = checks(c,data,panel,k)
            for name,(ok,size,err) in result.items():
                n,m,e = total.get(name,(0,0,0))
                total[name] = (n+1,max(m,size),max(e,err))
                if not ok:
                    raise ValueError((panel,k,name,size,err))
            print("panel",panel,"level",k,"bits",{n:r[1] for n,r in result.items()},
                  "seconds",round(perf_counter()-start,1),flush=True)
    print("count, largest coefficient bits, error bits",total)
    print("maximum actual length after rounding",Model.long)


if __name__=="__main__":
    main()
