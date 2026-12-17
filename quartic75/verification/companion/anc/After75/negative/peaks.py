"""Tests on the exterior disks of the fixed quartic. Run with python -I -B."""
import sys
import hashlib
from pathlib import Path

anc = Path(__file__).resolve().parents[2] / "Paper75" / "arxiv" / "anc"
sys.path.insert(0, str(anc))
from flint import arb, arb_poly, arb_series, ctx
import check
from contours import integral
from late_slope import _root


def get():
    if not __debug__:
        raise RuntimeError("The bounds require assertions.")
    data = (anc / "coefficients.json").read_bytes()
    data = data.replace(b'\r\n',b'\n').replace(b'\n',b'\r\n')
    assert hashlib.sha256(data).hexdigest() == (
        "03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c")
    _, g, _, _, _, _, _ = check.get()
    ctx.prec = 250
    return g


def density(g, u, w):
    """The oriented coefficient of Q^2 K^2 d(omega/(QK) - T df/(QK))."""
    p, q, delta, c, e, m = (g[k] for k in ("p","q","delta","c","s","m"))
    a, b, f, l, n, j, G, t0, t1, t3, t5 = g["x"]
    x = c*u+e*w
    Q = 1-u*u-w*w
    K = 1-p*u*u-q*w*w
    A = a+Q*(b+Q*f)
    B = l+Q*(n+Q*j)
    C = Q*(f*w-j*u)
    P = -B+C*u+2*p*G*u
    R = A+C*w+2*q*G*w
    T = t0+x*(t1+t3*x*x+t5*x**4)
    D = t1+3*t3*x*x+5*t5*x**4
    N = (-2*Q*K*(u*(b+5*Q*f/2)+w*(n+5*Q*j/2))
         +2*(u*(K+p*Q)*R-w*(K+q*Q)*P)
         +2*D*(c*w*(K+q*Q/m)-e*u*(K+p*Q/m))
         +4*delta*T*(1/m-1)*u*w)
    return Q, K, -e*u+c*w+g["d"], N


def full(g):
    A, m, E = [g[k] for k in ("A","m","E2")]
    zc = m*A/(m+1)
    assert E(0)>0 and E[2]>0 and E(zc)<0 and E(A)<0
    assert g["saddle"] < g["cutplus"] < A*(g["h0"]*arb(-2).exp())**(1/m)
    assert arb("-1.292") < g["cutneg"].log() < g["cent"].log()
    a, b = [g["late"](j,-1)[1] for j in (-2,"-1.292")]
    assert a>arb("2e-7") and b<-arb("2e-10")
    print("Full lower period at j = -2, -1.292", a.str(8), b.str(8))
    print("E2 at crest and at A", E(zc).str(8), E(A).str(8))


def minor_plus(g):
    """Strict positivity for the W-positive minor via Stokes' theorem."""
    m,p,q,c,e,d = [g[k] for k in ("m","p","q","c","s","d")]
    assert d/e > arb(".7") and (e-d)/c < arb(".12")
    assert 1 < p < q < 13 and m > 700
    assert arb(".04")*arb(13)**(1/m)<arb(".05")
    rect = [arb(".7").union(1), arb(0).union(arb(".12"))]
    assert abs(density(g,*rect)[3]) < 10000
    def visit(a, b, f, h, depth):
        Q,K,L,N = density(g,a.union(b),f.union(h))
        if Q < arb(".04") or K > 0 or L > 0 or N < 0:
            return 1
        assert depth<32
        if b-a>h-f:
            u = (a+b)/2
            return visit(a,u,f,h,depth+1)+visit(u,b,f,h,depth+1)
        w = (f+h)/2
        return visit(a,b,f,w,depth+1)+visit(a,b,w,h,depth+1)
    count = visit(arb(".7"),arb(1),arb(0),arb(".12"),0)
    w = arb(".08").union(arb(".081"))
    k = arb(0).union(arb(".00001"))
    u = ((1+k-q*w**2)/p).sqrt()
    Q,_,L,N = density(g,u,w)
    assert Q>arb(".09") and N<-arb(".5") and L<0
    assert 2*p*u<3 and 2*(arb(".05")/arb(".09"))**m<arb(".00001")
    assert g["saddle"]/arb(13)**(1/m)>arb(".02")
    assert 10000*arb(".04")**m/arb(".02")**2 < arb(".09")**m/12000
    print("W-positive minor, density boxes",count)


def horner(P,z):
    ans = 0
    for c in reversed(P.coeffs()):
        ans = ans*z+c
    return ans


def minor_minus_high(g):
    """Lower bounds on I'(h) after two integrations by parts, j >= -35."""
    p,q,D,E1,E2,L,A,m,G,Q,K,N,V,j0 = [
        g[k] for k in ("p","q","delta","E1","E2","L","A","m","G",
                        "Q","K","num","V","RR")]
    res = j0[3][2]
    assert g["xp"]>0
    kw = K.derivative()
    num,rem = divmod(N-Q*Q*kw*res, arb_poly([-g["xm"],1]))
    assert all(t.contains(0) for t in rem.coeffs())
    assert arb("-.25")<g["tm"]<g["xm"]<0
    assert (Q(arb("-.25"))/A)**m*(-K(arb("-.25"))) < g["h0"]*arb(-35).exp()
    assert g['U'](g['xm'])<-arb(".014") and g["W"](g['xm'])<0
    # R<=1/2. Coefficients of Phi_1(R)/R are bounded by one.
    P = []
    c = arb(1)
    for i in range(1,61):
        c *= -arb(2*i-1)/(2*i)
        P.append(c/i)
    poly = arb_poly(P)
    err = arb(0,"1e-16")
    assert arb(2)**(-59) < err.rad()
    def integrands(x):
        z = V-x*x
        k = horner(K,x)
        R = -k/(p*(z-L))
        assert abs(R[0])<arb(".5")
        w = (1+R).sqrt()
        phi0 = -1/(w*(1+w))
        phi1 = horner(poly,R)+err
        d = m/z+1/(z-L)
        M0 = horner(E1,z)/(2*z*z*(D*p*(z-L)).sqrt())
        # M1 = d/dz (M0/d)
        M1 = M0/d*(horner(E1.derivative(),z)/horner(E1,z)
                     -2/z-1/(2*(z-L))+(m/z**2+1/(z-L)**2)/d)
        wall = (-(m-1)*G-m*z*res
                +horner(num,x)/(K[2]*(x-g["xp"])*(-2*x)))
        br = -(m*z*k+z*z*horner(kw,x)/(-2*x))/(p*(z-L))
        a = wall+horner(E1,z)/(-2*D*horner(g["W"],x))-br*(M0*phi0+M1*phi1)/d
        factor = -2*x/(z*z)
        return ((a+horner(E2,z)/(-2*D*horner(g["U"],x)))*factor,
                (a+horner(E2,z)/(2*(D*q*(A-z)).sqrt()))*factor)
    def bound(a,b):
        X,mid = a.union(b),(a+b)/2
        u = arb_series([Q(X),1],prec=3)
        d = m/u+1/(u-L)
        M0 = horner(E1,u)/(2*u*u*(D*p*(u-L)).sqrt())
        M2 = ((M0/d).derivative()/d).derivative()
        assert M2[0]>0
        all_vals = integrands(arb_series([X,1],prec=3))
        v = integrands(arb_series([mid,1],prec=2))
        w = X-mid
        a0, b0 = [f[0]+w*f[1]+w**2*u[2]for f,u in zip(v,all_vals)]
        assert a0.is_finite() and b0.is_finite()
        return a0.union(b0).lower()
    left,tm,xm = arb("-.25"),g["tm"],g["xm"]
    def pieces(a,b,n):
        for i in range(n):
            yield a+(b-a)*i/n,a+(b-a)*(i+1)/n
    for a,b in pieces(left,tm,512):
        v=bound(a,b)
        assert v>0,(a,b,v)
    total = arb(0)
    for a,b in pieces(tm,xm,128):
        total += bound(a,b)*(b-a)
        assert total>0
    print("W-negative minor, high levels, endpoint integral lower bound",total.str(8))


def minor_minus_low(g):
    """Continue the high-level result down to the saddle."""
    m = g["m"]
    assert g["saddle"]**m>arb("1e-1200")
    assert g["saddle"]/arb(13)**(1/m)>arb(".02")
    assert abs(g["wconst"])<1 and abs(g["G"])<1 and m<800
    assert g["delta"]>10 and abs(g["K"][2])<13
    assert all(abs(b)<1 and abs(c)<20 for a,b,c in g["RR"])
    assert arb("1e-1200")/26>arb(-3000).exp()
    assert all(c>0 for c in g["E1"].coeffs())
    assert sum(map(abs,g["E2"].coeffs()))<30
    assert 2*(1+2*100+4*20*3000+800*50)+30/(20*arb(".014")*arb(".02")**2)<10**6
    val,f = g["late"](-35,-1)
    assert f-val>10**8
    print("W-negative minor at j = -35, I/|h|", (f-val).str(8))


if __name__ == "__main__":
    g = get()
    full(g)
    minor_plus(g)
    minor_minus_high(g)
    minor_minus_low(g)
    print("Peak checks passed.")
