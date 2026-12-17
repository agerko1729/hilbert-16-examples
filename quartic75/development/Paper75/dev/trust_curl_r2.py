"""An independent integral for the combined regular part, using the full corrections."""
from pathlib import Path
import sys, inspect
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tmp"/"r2"/"arxiv"/"anc"))
import check, periods, chords, full_slope, regular
from inputs import inputs, rational
from flint import arb, acb, acb_series, ctx

def regular_coeff(g,omega,nu,f,n=10368,depth=12):
    ctx.cap=depth
    p0,q0,_,_,_,m0,a0,data=inputs()
    y=list(map(rational,data["Y"]))
    uu,uw,r,s=regular.regular(p0,q0,m0,a0,y[:6])
    assert 0<y[6]<1 and all(abs(t)<10**16 for t in [uu,uw]+r+s)
    uu,uw,gamma=map(arb,(uu,uw,y[6]))
    r=list(map(arb,r))
    s=list(map(arb,s))
    d,c,e,p,q=[g[k] for k in ("d","c","s","p","q")]
    step=2*arb.pi()/n
    a,b,k,l,t,j,G,t0,t1,t3,t5=omega
    uc,w=[],[]
    fsum=acb_series([0])
    for i in range(n):
        th=acb((i+arb(1)/3)*step,arb(".19"))
        C,S=th.cos(),th.sin()
        J=p+(q-p)*S*S
        z=periods.profile(J,f,nu,depth-1)
        Q,K=1-z,1-J*z
        den=K+nu*J*Q
        U,W=z.sqrt()*C,z.sqrt()*S
        slope=-nu*(q-p)*S*C*Q/den
        Ut,Wt=-W+U*slope,U+W*slope
        x,y=c*U+e*W,c*W-e*U
        ell=(c*Wt-e*Ut)/(d+y)
        tau=(t0+t1*x+t3*x**3+t5*x**5)/(Q*K)
        B=-(l+t*Q+j*Q**2)+U*(2*G*p+Q*(k*W-j*U))
        D=a+b*Q+k*Q**2+W*(2*G*q+Q*(k*W-j*U))
        N=(B*Ut+D*Wt)/(Q*K)
        curl0=-2*(U*(b+2*k*Q)+W*(t+2*j*Q))-Q*(j*W+k*U)
        curl=(curl0+2*(U*D-W*B)/Q+2*(p*U*D-q*W*B)/K)/(2*den)
        R=W*(r[0]+r[1]*Q+r[2]*K)
        A=U*(s[0]+s[1]*Q+s[2]*K)
        fsum+=(R*Ut+A*Wt)/(Q*K)+(nu*curl-N)*(uu*U+uw*W)/K+ell*tau
        uc.append(curl)
        w.append(gamma*N-ell)
    print("All nodes sampled",flush=True)
    prim=[periods.primitive([c[j] for c in uc]) for j in range(depth)]
    for i,h in enumerate(w):
        fsum+=h*acb_series([u[i] for u in prim])
    rho=arb("-.11").exp()
    error=100*n*arb("1e24")*rho**n/(1-rho)**2
    return [(fsum[j]/n).real+arb(0,(error*200000**j).upper()) for j in range(depth)]

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions are required.")
    h,g,m,om,X,a,Y=check.get()
    f=g["Q"](X).log()+g["K"](X).log()/m
    periods.domain(h,om,1/m,f)
    chords.circle(g)
    if sys.argv[1:]==["probe"]:
        print(regular_coeff(g,om,1/m,f,n=16,depth=2)[1].str(12))
    else:
        scope=vars(periods).copy()
        code=inspect.getsource(periods.jets).replace("range(13)","range(14)").replace("legendre_p_root(13","legendre_p_root(14")
        assert code!=inspect.getsource(periods.jets)
        exec(code,scope)
        cm=scope["jets"](h,m,X,om)
        assert all(b.overlaps(c) for b,c in zip(cm,periods.jets(h,m,X,om)))
        D=regular_coeff(g,om,1/m,f)
        for j,val in enumerate(D): print("D",j,val.str(9))
        full_slope.verify(a,cm,D)
