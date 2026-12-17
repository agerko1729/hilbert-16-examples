"""Low-height sign brackets and derivatives, adapted from quartic75."""
from flint import arb, ctx
from contours20 import root

def inner_slope(g,hi):
    """Derivative with respect to f=log t of the low common inner portion."""
    m,Q,K,N = [g[k] for k in ("m","Q","K","num")]
    def edge(j):
        x = g['close'](hi,j)[0]
        return N(x)/(Q(x)*(Q(x)*K.derivative()(x)+m*K(x)*Q.derivative()(x)))
    assert (hi/(g["L"]-arb("1e-60")))**m < arb("1e-66")
    return m*(edge(2)-edge(3)+arb(0,"1e-35"))

def ring_slope(g,lo,hi,n):
    """t times the f derivative of the extra outer term."""
    p,q,nu,K,Q = [g[k] for k in ("p","q","nu","K","Q")]
    t = lo.union(hi)
    def end(x0,x1):
        def at(t):
            return root(lambda x:Q(x)*(-K(x))**nu-t,x0,x1)
        start = (g["xr"] if x0>0 else -g["xr"]) if lo == 0 else at(lo)
        x = start.union(at(hi))
        return arb.atan2(g["W"](x),g["U"](x)), (-K(x))**nu*g["T"](x)/K(x)
    a,left = end(g["tp"],g["xr"])
    b,right = end(-g["xr"],g["tm"])
    b += 2*arb.pi()
    assert a<b
    A1,A2,j1,j2,G=[g[k] for k in ("A1","A2","f1","f2","G")]
    A1p, A2p = A1.derivative(), A2.derivative()
    h = (b-a)/n
    one = arb("0.5 +/- 0.5")
    def kernel(th):
        si,co=th.sin_cos()
        J=p+g["delta"]*si*si
        if lo == 0:
            # The outer root lies between .99 t and 1.01 t.
            assert hi < arb("4e-9")
            z=arb(0,"1e-8")
        else:
            z=t*arb("1 +/- .01")
            for j in range(5):
                nxt=t/(J*(1-z)-1)**nu
                if not j:
                    assert z.contains_interior(nxt)
                z=nxt
        k=1-J*(1-z)
        assert k+nu*J*z<0
        r=(1-z).sqrt()
        u,w=r*co,r*si
        C=z*(j1*w-j2*u)
        B=-A2(z)+u*(C+2*G*p)
        D=A1(z)+w*(C+2*G*q)
        curl=-2*(u*A1p(z)+w*A2p(z))-z*(j1*u+j2*w)
        return (t*(curl+2*(p*u*D-q*w*B)/k)+
                2*(-k)**nu*(u*D-w*B))/(2*(k+nu*J*z))
    return h*sum(kernel(a+(j+one)*h)for j in range(n))+left-right

def geometry(g):
    L,A,V,m,p,q,d,c,e=[g[k]for k in ("L","A","V","m","p","q","d","c","s")]
    assert arb(".013")<L<arb(".014")<arb(".9")<A<V<1
    assert arb("1.01")<p<arb("1.1") and 10<q<11 and 2788<m<2790
    assert 0<c<1 and 0<e<1 and arb(".2")<d<arb(".3")
    assert c/q.sqrt()-d>arb(".001")
    assert e/p.sqrt()>d and g["K"](0)>0
    xp,xm,X=g["xp"],g["xm"],g["X"]
    assert -V.sqrt()<g["tm"]<xm<0<X<xp<g["tp"]<V.sqrt()
    for x,side in ((xp,1),(xm,-1)):
        y=x+arb(0,"1e-60")
        assert side*g["W"](y)>arb(".01") and side*g["U"](y)>0
        assert side*g["K"].derivative()(y)<0
        assert (X<y<g["tp"] if side>0 else g["tm"]<y<X)
    assert L/2<g["saddle"]<g["cutplus"]
    assert abs(g["G"])<1
    for E in (g["E1"],g["E2"]):
        assert sum(abs(E[k])for k in range(3))<20000

def check(g,integer_m=False):
    if not __debug__: raise RuntimeError("Assertions required")
    geometry(g)
    a0=g["m"]*(g["RR"][3][2]-g["RR"][2][2])
    d0=g["tail"]
    print("Low tail coefficients",a0.str(8),d0.str(8),flush=True)
    assert (185762<a0<185765 if integer_m else 185802<a0<185804)
    assert arb("-.031")<d0<arb("-.030")
    with ctx.workprec(240):
        for index,left,right,s,n in [
            (1,"4e-9","4e-8",1,32768),
            (0,".0032",".0041",-1,2048),
            (1,".0032",".0041",-1,2048)]:
            lo,hi=arb(left),arb(right)
            assert 0<lo<hi<g["L"]/2
            vals=[g["low"](t,n=n)[index]for t in (lo,hi)]
            ds=lo.union(hi)*inner_slope(g,hi)
            if index:ds+=ring_slope(g,lo,hi,n)
            print("Low values and scaled slope",1-2*index,left,right,
                  *(a.str(8,more=True)for a in vals+[ds]),flush=True)
            assert -s*vals[0]>1000 and s*vals[1]>1000
            if s>0:assert arb(".011")<ds<arb(".042")
            else:assert -764<ds<-593
if __name__=="__main__":
    from macro20 import model
    check(model())
