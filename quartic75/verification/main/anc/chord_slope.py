"""Certify a simple zero in each of the twelve pairs of short-chord brackets."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from flint import arb, acb
import chords
import periods

# True endpoints are (n +/- 1)/10**100. Their last digits matter.
centers = (
    912258776110403104714467762117796592982950399527652649349275187445339487841844713065881373356438859,
    19966702271810546774287187423755460163884757056296433338323169566656680782538821457107902816476748,
    17342457816739098797745435791357410126182343957892136877209314550248731983621314604611962299190630,
    14140403952596494814524270526596984632911561081138646182517331004742133891402049863729491645788547,
    9999947503195471077601430076775428657445404178221672957584947354350241885139141986628247776917213,
)
# Endpoints for lambda=v/a_* are n/100000 and (n+1)/100000.
scaled = (523276, 238370, 134627, 77963, 42142, 18883, 5048)
# Floors of the scaled Taylor coefficients at ten decimal places.
floors = (-51289435781, 21972394288281, -738392025742242, 4859503075397657,
          -8606777639420878, 4529882968116251, -661756816211766, 18536605496127)


def endpoints(g, x, v):
    """Verify both wall roots, also for the wider arc near v=.0912."""
    Q, K, nu = g["Q"], g["K"], g["nu"]
    f = lambda z: (Q(z)/Q(x)).log()+nu*(K(z)/K(x)).log()+v*v
    df = lambda z: Q.derivative()(z)/Q(z)+nu*K.derivative()(z)/K(z)
    a,b = [chords._root(f,df,x+i*v) for i in (-1,1)]
    assert g["xm"]<a<x<b<g["xp"] and 0<Q(b)<Q(a)
    assert all(g["U"](z)>0 and g["W"](z)<0 for z in (a,b))
    return a,b


def test(g, x, v):
    a,b = endpoints(g,x,v)
    wall,arc = chords._funcs(g,v,x)
    tol = arb("1e-208")
    f = acb.integral(wall,a,b,rel_tol=tol,abs_tol=tol)
    h = acb.integral(arc,g["Q"](b),g["Q"](a),rel_tol=tol,abs_tol=tol)
    assert f.is_finite() and h.is_finite()
    assert f.imag.contains(0) and h.imag.contains(0)
    return (f+h).real


def wide(g, x, v):
    """Bound the analytic continuation on |v'-v| <= 2e-10."""
    Q,K,nu = g["Q"],g["K"],g["nu"]
    def disc(t):
        u=arb(0,t.upper())
        return acb(u,u)
    rv = arb("2e-10")
    rx = arb("1e-8")
    a,b = endpoints(g,x,v)
    for z in (a,b):
        y = z + disc(rx)
        assert Q(y).real>0 and K(y).real>0
        df = Q.derivative()(z)/Q(z)+nu*K.derivative()(z)/K(z)
        ddf = sum(mu*(2*p[2]/p(y)-(p.derivative()(y)/p(y))**2)
                  for mu,p in ((1,Q),(nu,K)))
        assert abs(df)*rx > abs(ddf)*rx**2/2 + 2*v*rv+rv**2
    a,b = a+disc(rx),b+disc(rx)
    assert all(g["U"](z).real>0 and g["W"](z).real<0 for z in (a,b))
    assert Q(a).real>Q(b).real
    wall,arc = chords._funcs(g,v+disc(rv),x)
    for p,q,fun in ((a,b,wall),(Q(b),Q(a),arc)):
        for j in range(256):
            t=arb(2*j+1,1)/512
            bound=abs((q-p)*fun(p+(q-p)*t,True))
            assert bound<50


def verify(h,g,m,om,x,t,Y):
    """Arguments as returned by check.get()."""
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    ft = g["Q"](x).log()+g["K"](x).log()/m
    v3 = (ft-g["A"].log()-(g["h0"].log()+3)/m).sqrt()
    assert v3 > arb(".095")
    old = [v3] + list(map(arb,[".0021",".0018",".0015",".00125",".0005"]))
    old.extend(t*arb(i) for i in ["4","1.9","1",".6",".3",".1",".02"])
    assert 0<t<arb("3e-22")
    chords.circle(g)
    r = arb(chords.RADIUS)
    endpoints(g,x,arb(".095"))
    assert (len(centers),len(scaled),len(floors))==(5,7,8)
    wide(g,x,arb(centers[0])/10**100)
    for i,n in enumerate(centers):
        a,b = [arb(n+k)/10**100 for k in (-1,1)]
        assert old[i+1]<a<b<old[i] and b<arb(".095")
        if i: assert b+arb("1e-10")<r
        z,w = [(-1)**i*test(g,x,v) for v in (a,b)]
        assert z>arb("1e-165") and -w>arb("1e-165")
        print("Chord pair", i+1, "v =", ((a+b)/2).str(9), flush=True)
    c = periods.jets(h,m,x,om)
    D = [10**386*t**j*w for j,w in zip(range(3,26,2),c)]
    d = []
    for j,n in enumerate(floors):
        a,b=arb(n)/10**10,arb(n+1)/10**10
        assert a<D[j]<b
        d.append(a.union(b))
    # Uniform error for both scaled series on 0 < lambda <= 6.
    tail = sum(j*abs(w)*6**(j-3) for j,w in zip(range(19,26,2),D[8:]))
    assert 6*t/r < arb(".1")
    tail += 10**386 * 54 * (6*t/r)**27
    assert tail < arb("1e-17")
    def poly(u,k=0):
        return sum((j if k else 1)*w*u**(j-3)
                   for j,w in zip(range(3,18,2),d)) + arb(0,"1e-17")
    for i,n in enumerate(scaled):
        a,b = [arb(n+k)/10**5 for k in (0,1)]
        assert arb(".05")<a<b<6 and old[i+6]<a*t<b*t<old[i+5]
        assert -(-1)**i*poly(a)>arb(".0001") and (-1)**i*poly(b)>arb(".0001")
        assert (-1)**i*poly(a.union(b),1)>1
        print("Chord pair", i+6, "v/a_* =", a.union(b).str(7), flush=True)
    print("24 short-chord sign and slope checks passed.")


def main():
    from check import get
    verify(*get())


if __name__=="__main__":
    main()
