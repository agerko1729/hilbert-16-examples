"""Count the zeros of the two low exterior tests uniformly on 0 < t <= L0/2."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from peaks import get, check, arb
from low_slope import reference
from lowcheck import _geometry


def ring(g,lo,hi):
    """low_slope.ring_slope formula, using the enclosure .99 t <= z <= 1.01 t."""
    p,q,nu,K,Q = [g[k] for k in ("p","q","nu","K","Q")]
    t = lo.union(hi)
    z = (arb(".99")*lo).union(arb("1.01")*hi)
    def end(x):
        return arb.atan2(g["W"](x),g["U"](x)), (-K(x))**nu*g["T"](x)/K(x)
    a,left = end((g["V"]-z).sqrt())
    b,right = end(-(g["V"]-z).sqrt())
    b += 2*arb.pi()
    assert a<b
    A1,A2,j1,j2,G=[g[k] for k in ("A1","A2","f1","f2","G")]
    A1p,A2p=A1.derivative()(z),A2.derivative()(z)
    a1,a2=A1(z),A2(z)
    n=4096
    h=(b-a)/n
    one=arb("0.5 +/- 0.5")
    r=(1-z).sqrt()
    def kernel(th):
        si,co=th.sin_cos()
        J=p+g["delta"]*si*si
        k=1-J*(1-z)
        assert k+nu*J*z<0
        u,w=r*co,r*si
        C=z*(j1*w-j2*u)
        B=-a2+u*(C+2*G*p)
        D=a1+w*(C+2*G*q)
        curl=-2*(u*A1p+w*A2p)-z*(j1*u+j2*w)
        return (t*(curl+2*(p*u*D-q*w*B)/k)+
                2*(-k)**nu*(u*D-w*B))/(2*(k+nu*J*z))
    return h*sum(kernel(a+(j+one)*h)for j in range(n))+left-right


def low(g):
    _geometry(g)
    m,Q,K,N,hi = [g[k] for k in ("m","Q","K","num","L")]
    hi /= 2
    def slope(j):
        x = g['close'](hi,j)[0]
        return N(x)/(Q(x)*(Q(x)*K.derivative()(x)+m*K(x)*Q.derivative()(x)))
    assert (hi/(g["L"]-arb("1e-60")))**m<arb("1e-66") and abs(g["G"])<6
    common = m*(slope(2)-slope(3)+arb(0,"1e-35"))
    assert -14000<common<-13000
    print("Low common slope, reference omitted", common.str(9))
    def pos(t):
        return g['low'](t)[0]+reference(g,t)
    def neg(t):
        return g['low'](t)[1]-reference(g,t)
    lo=arb("1e-28")
    a,b=map(arb,("1.546e-22","2e-22"))
    assert pos(lo)<0 and pos(hi)<0
    assert -m*reference(g,a)>10**8
    assert -m*reference(g,b)<1
    assert pos(a)-14000*(b/a).log()>10**5
    a,b,c,d=map(arb,("1.472e-22","1.5e-22","2e-5",".0001"))
    assert neg(lo)>0 and neg(hi)<0
    outer=ring(g,arb(0),d)
    assert arb(".4")<outer<arb(".8"),outer
    print("Low t times ring slope through .0001",outer.str(7,more=True))
    assert m*a*reference(g,a)+arb(".8")<0
    assert neg(a)+arb(".8")*(1/a-1/b)<-10**20
    assert m*b*reference(g,b)-14000*c+arb(".4")>0
    assert m*reference(g,c)>-1
    assert neg(c)-14001*(d/c).log()>8000
    for i in range(7):
        a=d*2**i
        b=min(2*a,hi)
        assert a<b
        r=ring(g,a,b)
        assert r<13000*a,(a,b,r)
    assert b.overlaps(hi)
    print("Low sign count passed. Exactly two central and three annular zeros per side.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires assertions.")
    if sys.argv[1:] != ["--reuse-reference"]:
        check.reference()
    low(get())
