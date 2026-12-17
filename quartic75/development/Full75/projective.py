"""Numerical prototype of the real period formula. This is not a certificate.

Run python -I -B projective.py --help. All calculations are on one fixed level.
Midpoint rounding and truncated series discard errors. The printed last terms
indicate convergence, and have no status as upper bounds.
"""
import argparse
from decimal import Decimal
import json
from pathlib import Path
import sys
from time import perf_counter

from flint import arb as R, acb as C, arb_series as PS, ctx, fmpq


SOURCE = Path(__file__).resolve().parents[1] / "Paper75" / "arxiv" / "anc"
sys.path.insert(0, str(SOURCE))
from regular import regular


def q(x):
    return fmpq(*Decimal(x).as_integer_ratio())


def info(x):
    return x.str(14, radius=False)


def mid(s):
    return PS([x.mid() for x in s.coeffs()])


def ev(s, x):
    v = 0
    for a in reversed(s.coeffs()):
        v = v*x+a
    return v


def integral(s):
    return sum(2*a/(i+1) for i, a in enumerate(s.coeffs()) if i % 2 == 0)


def remdiv(s, a, b):
    """Divide a finite polynomial by X^2+a X+b, returning only the quotient."""
    r = list(s.coeffs())
    for i in range(len(r)-1, 1, -1):
        r[i-1] -= a*r[i]
        r[i-2] -= b*r[i]
    return PS(r[2:])


class Level:
    def __init__(self, z):
        data = json.loads((SOURCE/"coefficients.json").read_text())
        P, Q, D, E, M = map(q, data["geometry"].values())
        self.p, self.q, self.d, self.m = map(R, (P, Q, D, M))
        self.c, self.e = R((1-E**2)/(1+E**2)), R(2*E/(1+E**2))
        uu, uw, rc, sc = regular(P, Q, M, list(map(q, data["omega"])), list(map(q, data["Y"][:6])))
        self.uu, self.uw = R(uu), R(uw)
        self.rc, self.sc = list(map(R, rc)), list(map(R, sc))
        self.gamma = R(data["Y"][6])
        self.omega = list(map(R, data["omega"]))
        self.a = R(data["ordinary_scale"])
        self.Z = R(z)
        self.S = R("69925.17016450179702994941171469148800")*self.a**16/32768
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
        self.cheb = self.Z
        for _ in range(4):
            self.cheb = 2*self.cheb**2-1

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

    def period(self, count, trace, edges=(), quiet=False):
        if not edges:
            edges = [R(2*i-count)/count for i in range(count+1)]
            edges[count//2], edges[1+count//2] = -R(1)/count, R(1)/count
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
            if trace:
                print("panel", i+1, "/",count, info(p[-1][ctx.cap-1]), flush=True)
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
        if not quiet: print("beta", info(beta), "rho", info(rho), "U",info(U),"V",info(V), flush=True)
        tails, models = [], []
        period = R.pi()*V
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
            tails.append(max(abs(k[n]).upper() for k in (score,v,gauge)
                             for n in range(ctx.cap-10,ctx.cap-5)))
            if trace: print('tail',i, info(tails[-1]),flush=True)
            models.append([v, gauge, score.integral()])
            period = period+integral(score)
        if not quiet: print("largest sampled high-degree coefficient", info(max(tails)), flush=True)
        if not quiet: print("M / (2 pi)", info(period/(2*R.pi())))
        approx = -period/(2*R.pi()*self.S)
        if not quiet: print("normalized", info(approx), "Cheb",info(self.cheb), "difference",info(approx-self.cheb))
        a = (self.Z+1)/2
        return [U,V/a,beta,rho/a], models, period


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--z", default="0")
    p.add_argument("--degree", type=int, default=460)
    p.add_argument("--panels", type=int, default=25)
    p.add_argument("--dps", type=int, default=530)
    p.add_argument("--trace", action="store_true")
    p.add_argument("--grid", default="", help="integer edges separated by commas. Last endpoint is scale.")
    a = p.parse_args()
    assert a.degree>=12 and a.panels%2 == 1 and a.panels>=5 and a.dps>=110
    ctx.cap = a.degree
    ctx.dps = a.dps
    t = perf_counter()
    grid = [R(int(x)) for x in a.grid.split(',')] if a.grid else []
    Level(a.z).period(a.panels, a.trace,[x/grid[-1] for x in grid])
    print("seconds", round(perf_counter()-t,1))


if __name__ == "__main__":
    main()
