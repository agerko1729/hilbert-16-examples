"""Certified values and slopes at low and middle levels.

Call check(g) after verifying the reference for g. Use python -I -B
low_slope.py to check the reference as well.
"""
if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from flint import arb, ctx
from contours import root, integral
from late_slope import rad

# (i, left, right, sign at right), in t=|h|^(1/m).
# Low tests use the upper side. Middle tests use the lower side.
low_tests = [
    (1, "1.544e-22", "1.546e-22", 1),
    (1, ".0022", ".0029", -1),
    (-1, "1.469e-22", "1.472e-22", -1),
    (-1, "5e-6", "1e-5", 1),
    (-1, ".0022", ".0029", -1),
]

def reference(g,t):
    # This interval is proved by check.reference().
    return -arb("1 +/- .01")*arb("1e-16000")*(g["A"]/t)**g["m"]/g["A"]

def inner_slope(g,i,lo,hi):
    """Derivative with respect to f=log t of the low common inner portion."""
    m,Q,K,N = [g[k] for k in ("m","Q","K","num")]
    def edge(j):
        x = g['close'](hi,j)[0]
        return N(x)/(Q(x)*(Q(x)*K.derivative()(x)+m*K(x)*Q.derivative()(x)))
    assert (hi/(g["L"]-arb("1e-60")))**m < arb("1e-66")
    return m*(-i*reference(g,lo).union(reference(g,hi))
               + edge(2)-edge(3)+arb(0,"1e-35"))

def ring_slope(g,lo,hi):
    """t times the f derivative of the extra outer term."""
    p,q,nu,K,Q = [g[k] for k in ("p","q","nu","K","Q")]
    t = lo.union(hi)
    def end(x0,x1):
        def at(t):
            return root(lambda x:Q(x)*(-K(x))**nu-t,x0,x1)
        x = at(lo).union(at(hi))
        return arb.atan2(g["W"](x),g["U"](x)), (-K(x))**nu*g["T"](x)/K(x)
    a,left = end(g["tp"],g["xr"])
    b,right = end(-g["xr"],g["tm"])
    b += 2*arb.pi()
    assert a<b
    A1,A2,j1,j2,G=[g[k] for k in ("A1","A2","f1","f2","G")]
    A1p, A2p = A1.derivative(), A2.derivative()
    n = 4096
    h = (b-a)/n
    one = arb("0.5 +/- 0.5")
    def kernel(th):
        si,co=th.sin_cos()
        J=p+g["delta"]*si*si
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

def low(g):
    from lowcheck import _geometry
    _geometry(g)
    assert abs(g["G"])<6
    ends = [arb("1e-28"), arb("1e-16"), g["L"]/20, g["L"]/2]
    assert len(low_tests)==5
    for (i,l,r,s), j in zip(low_tests, (0,2,0,1,2)):
        lo,hi=arb(l),arb(r)
        assert ends[j]<lo<hi<ends[j+1]
        for t,sign in ((lo,-s),(hi,s)):
            v=g["low"](t)[0 if i==1 else 1]+i*reference(g,t)
            assert sign*v>1
        ds=inner_slope(g,i,lo,hi)
        if i==-1:
            ds+=ring_slope(g,lo,hi)/lo.union(hi)
        print("Low slope",i,l,r,ds.str(8,more=True),flush=True)
        assert s*ds>1000

# Centers of the five brackets of half-width 10^-11 in t.
middle_tests = [
    (1, ".040099780596", -1),
    (1, ".113918311721", 1),
    (1, ".642262595813", -1),
    (-1, ".114283626142", 1),
    (-1, ".634596314226", -1),
]

def disk_slope(g,i,lo,hi):
    """I'(h) for a lower middle arc. Regular integrals are oriented uphill in Q."""
    A,L,Q,K,H,U,W,delta,p,q,m=[g[k]for k in
                    ('A','L','Q','K','H','U','W','delta','p','q','m')]
    t=lo.union(hi)
    def close(j):
        x,_,w=g["close"](t,j)
        return x,H(x,w,j)
    x_m,Hm=close(3)
    if i==1 and (hi/g["Yp"])**m < arb("1e-65"):
        x,Hx=close(2)
    else:
        l,r=((g["X"],g["xp"])if i==1 else(-g["xr"]+arb("1e-5"),g["tm"]))
        def other(t):
            return root(lambda u:(Q(u)/t)**m*K(u)-i,l,r)
        x=other(lo).union(other(hi))
        assert l<x<r
        Hx=H(x)
    assert U(x_m)<0 and W(x_m)<0 and i*U(x)>0
    assert not W(x).contains(0) and (i==1 or W(x)<0)
    y,z=Q(x_m),Q(x)
    def bottom(t):
        d=(lambda u:p*(u-L))if i==1 else(lambda u:q*(A-u))
        return root(lambda u:d(u)-(t/u)**m,L,t*arb('1.03'))
    a=bottom(lo).union(bottom(hi))
    r=A+arb(0,'1e-61')
    assert (t/y)**m<arb('1e-65') and a<z<y<r
    assert q*(A-r.lower())+i*(t/r.lower())**m>0
    assert q*(A-r.upper())+i*(t/r.upper())**m<0
    tol='1e-11'
    def reg(isu):
        E=g['E2' if isu else 'E1']
        def kernel(v,analytic):
            w=z+(y-z)*v
            d=q*(A-w)if isu else p*(w-L)
            u2=d+(t/w).pow(m,analytic=analytic)
            return E(w)/(w*w*u2.sqrt(analytic=analytic))
        return (y-z)*integral(kernel,0,1,tol)/(2*delta.sqrt())
    edge=i*(g['G']*(1/z-1/y)+Hm-Hx)
    crest=rad(g,True,r,y,tol)
    if i==1:
        return edge-2*crest-reg(True)+rad(g,False,a,y,tol)+(
            1 if W(x)>0 else -1)*rad(g,False,a,z,tol)
    return edge+2*crest+rad(g,True,a,y,tol)+rad(g,True,a,z,tol)-reg(False)

def middle(g):
    d,m=arb(".005"),g["m"]
    assert arb("1e5")*(d/arb(".04"))**(m/2)/(d*(m/2-1))<arb("1e-140")
    ends=[g["L"]/2,arb(".055"),arb(".18"),arb(".72")]
    assert len(middle_tests)==5
    for (i,u,s),j in zip(middle_tests,(0,1,2,1,2)):
        lo=arb(u)-arb('1e-11')
        hi=arb(u)+arb('1e-11')
        assert ends[j]<lo<hi<ends[j+1]
        assert lo>arb('.04')
        if i==1:
            if j==0: assert (hi/g["Yp"])**m < arb("1e-65")
            else: assert (lo/g["Yp"])**m > arb("1e-65")
        for t,sign in ((lo,-s),(hi,s)):
            v=g['middle'](t,i)-i*reference(g,t)
            assert sign*v>arb('1e-14'), v.str(16,more=True)
        slope=disk_slope(g,i,lo,hi)
        print('Middle slope',i,u,slope.str(8,more=True),flush=True)
        assert s*i*slope>arb('1e-5')

def check(g):
    if not __debug__:
        raise RuntimeError("The certificate requires assertions.")
    with ctx.workprec(250):
        low(g)
        middle(g)
        print("Simple exterior brackets through t = .72: 2 x 5 + 2 x 3 + 2 = 18.")

if __name__=="__main__":
    import check as main
    main.reference()
    check(main.get()[1])


