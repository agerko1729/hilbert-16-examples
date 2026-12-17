"""Uniform bounds for the two-cut annulus and adjacent lower major period."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from peaks import get, arb, integral, check, _root
from low_slope import reference


def geometry(g):
    p,q,L,A,D,m,s = (g[k]for k in ("p","q","L","A","delta","m","saddle"))
    assert all(v>0 for v in g["E1"].coeffs())
    assert sum(abs(v) for v in g["E2"].coeffs())<30
    assert D>10 and 12<q<13 and 735<m<736
    assert L/2<s<arb(".112")<arb(".18")<m*A/(m+1)
    assert L/(2*q**(1/m))>arb(".012")
    # Common upper bound for any integral of the U derivative kernel.
    # Split both branches at z=.18. The U radicand is concave on [l,r].
    assert q*(A-arb(".18"))-(arb(".112")/arb(".18"))**m>8
    k=30/(2*D.sqrt()*arb(".012")**2)
    assert 2*k/arb(8).sqrt()<25000
    assert all(abs(v)<20 and abs(w)<1 for _,w,v in g["RR"])
    assert abs(g["wconst"])<1 and abs(g["G"])<1


def edge(g,t):
    """Gamma(left inner) - Gamma(right inner) + Gamma(right outer) - Gamma(left outer)."""
    Q,K,m,G,F = [g[k] for k in ("Q","K","m","G","F")]
    def Gamma(x,j=None,w=None):
        return -(m-1)*G/Q(x)-F(x,w,j)
    def inner(j):
        x,_,w=g["close"](t,j)
        assert Q(x)>arb(".115")
        return Gamma(x,j,w)
    def outer(a,b,sgn):
        def at(t):
            return _root(lambda x:Q(x)*(-K(x))**(1/m)-t,a,b)
        x=at(t.lower()).union(at(t.upper()))
        assert Q(x)<g["L"] and Q(x)<arb(".025")
        assert sgn*g["W"](x)>0 and sgn*g["U"](x)>0
        return Gamma(x)
    return (inner(3)-inner(2)
            +outer(g["tp"],g["xr"],1)-outer(-g["xr"],g["tm"],-1))


def annulus(g):
    p,q,L,A,D,m,s = (g[k]for k in ("p","q","L","A","delta","m","saddle"))
    assert (s/L)**m<arb(".00004")
    # Lower bound for each W contribution from L to the cut.
    def fn(z,an):
        r=(p*(z-L)+arb(".00004")).sqrt(analytic=an)
        return g["E1"](z)/(2*D.sqrt()*z*z*r)
    w=integral(fn,L,arb(".115"))
    assert w>25000
    # Bounds for the integrals of U close to l and r.
    assert q*(A-arb(".03"))-(s/arb(".03"))**m>10
    assert m*(s/arb(".115"))**m/arb(".115")<q/2
    ul=30/(D.sqrt()*arb(".012")**2)*arb(".03")/arb(10).sqrt()
    ur=30/(D.sqrt()*arb(".115")**2)/(q/2).sqrt()
    n=16
    vals=[]
    for k in range(n):
        a,b=[L/2+(s-L/2)*arb(j)/n for j in (k,k+1)]
        vals.append(edge(g,a.union(b)).upper())
    u=max(vals)+2*(ul+ur-w)
    assert u < -10000
    t=L/2
    v=-g['low'](t)[1]+reference(g,t)
    assert v>8000
    print("Annular edge upper bound",max(vals).str(8))
    print("Lower annulus, I'(h) upper bound",u.str(8))
    print("Lower annulus, initial I/|h|",v.str(8,more=True))


def lower_major(g):
    m,s,K = (g[k]for k in ("m","saddle","K"))
    assert s**m>arb("1e-1200") and abs(K[2])<13
    assert arb("1e-1200")/26>arb(-3000).exp()
    assert s/arb(13)**(1/m)>arb(".02")
    assert 2*(1+2*100+4*20*3000+800*50)+4*25000 < 10**6
    t=arb(".112")
    v=g["middle"](t,-1)+reference(g,t)
    assert v<-10**8
    print("Lower major, I/|h| at t=.112",v.str(8))


def central(g):
    """Both lower central wall contacts are close throughout L0/2 <= t <= .026."""
    p,q,L,A,D,m,s = (g[k] for k in ("p","q","L","A","delta","m","saddle"))
    a,b=L/2,arb(".026")
    assert a<b
    def Gamma(j):
        x,_,w=g["close"](a.union(b),j)
        assert g["Q"](x)>arb(".115")
        sg=1 if j==2 else -1
        assert sg*g["W"](x)>0 and sg*g["U"](x)>0
        return -(m-1)*g["G"]/g["Q"](x)-g["F"](x,w,j)
    edge=Gamma(2)-Gamma(3)
    z=arb(".0265")
    assert p*(z-L)-(b/z)**m>0 and q*(A-1)+b**m<0
    w=integral(lambda v,k:g["E1"](v)/(2*v*v*(D*p*(v-L)).sqrt(analytic=k)),
               z,arb(".115"))
    ur=30/(D.sqrt()*arb(".115")**2*q.sqrt())
    diff=edge+2*(w-ur)
    assert diff>3000
    assert -g["low"](a)[0]-reference(g,a)>8000
    print("Lower central I'(h) lower bound through .026",diff.lower().str(8))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires assertions.")
    # Reference from the full paper. Optional quick rerun accepts its bound.
    if sys.argv[1:] != ["--reuse-reference"]:
        check.reference()
    g=get()
    geometry(g)
    annulus(g)
    lower_major(g)
    central(g)
    print("Saddle approach checks passed.")
