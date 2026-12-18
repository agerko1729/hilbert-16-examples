"""Analytic full-oval coefficients with rigorous Fourier quadrature errors."""
from flint import acb,arb,acb_series,ctx
def guess(J,f,nu):
    z=acb("0.0804")
    for _ in range(9):
        Q,K=1-z,1-J*z
        z=(z+(Q.log()+nu*K.log()-f)/(1/Q+nu*J/K)).mid()
    assert abs(z-arb(".0804"))<arb(".0012")
    return z
def residual(z,J,f,nu):
    return 2*abs(1-(f-nu*(1-J*z).log()).exp()-z)

def domain(g,v,f):
    """Bounds on complex, conjugation-symmetric parameter boxes."""
    _,_,_,d,c,e,p,q,_,_=g
    m=v[3]
    nu=1/m
    H=arb(".35")
    assert abs(c)<1 and abs(e)<1 and abs(p)<2 and abs(q)<11
    assert abs(nu)<arb(".0004") and 2700<abs(m)<2900
    assert abs(d)<1 and d.real>arb(".28")
    radius=arb(".00004")
    # J = p+(q-p) sin²(theta) on the whole strip.
    J=abs(p)+abs(q-p)*H.cosh()**2
    assert J<12 and arb(".0816")*J<arb(".96")
    assert max(abs(arb(".04").log()+arb("1.25")),abs(arb(2).log()+arb("1.25")))**2+(arb.pi()/2)**2<arb("2.54")**2
    a=(f+arb("1.25")*nu).exp()
    assert abs(1-a-arb(".0804"))+abs(a)*((radius+arb("2.54")*abs(nu)).exp()-1)<arb(".0012")
    assert abs(nu)*J/arb(".04")<arb(".5")
    # Compare L to d*(1+sin(theta-alpha)), with a fixed real alpha.
    alpha=(e.real.mid()/c.real.mid()).atan().mid()
    rot=abs(e-alpha.sin())+abs(c-alpha.cos())
    assert rot<arb(".000001")
    N=1024
    step=arb.pi()/N
    u=arb(0,radius.upper());ff=f+acb(u,u)
    mingap=arb(1)
    for h in [arb(".05"),H]:
        for j in range(N):
            x=(2*j+1)*step+arb(0,step.upper())
            t=acb(x,h)
            J=p+(q-p)*t.sin()**2
            z=guess(J.mid(),f.mid(),nu.mid())
            res=residual(z,J,ff,nu)
            gap=abs(d)*(h.cosh()+(x-alpha).sin())-(2*(abs(z-d*d)+res)+rot)*h.cosh()
            assert gap>arb("1e-5")
            if gap.lower()<mingap:mingap=gap.lower()
    print("Rouche lower bound",mingap.str(7),flush=True)
    assert mingap>arb("1e-5")
def profile(J, f, nu, depth):
    z = guess(J, f, nu)
    err = arb(0, residual(z, J, f, nu).upper())
    z += acb(err, err)
    # (a-bz) z_f = -(1-z)(1-Jz)
    a, b = 1 + nu*J, (1+nu)*J
    w = [z, -(1-z)*(1-J*z)/(a-b*z)]
    for k in range(1, depth):
        h = (1+J)*w[k] - J*sum(w[i]*w[k-i] for i in range(k+1))
        h += b*sum(w[i]*(k+1-i)*w[k+1-i] for i in range(1, k+1))
        w.append(h/((k+1)*(a-b*z)))
    return acb_series(w)


def primitive(row):
    n = len(row)
    v = acb.dft(row)
    v[0] = acb(0)
    for i in range(1, n):
        v[i] /= acb(0, i if i <= n//2 else i-n)
    return acb.dft(v, inverse=True)


def matrix(g,C,m,f,n=1152,depth=11):
    """Analytic ordinary coefficients in f, normalized by 2π."""
    _,_,_,d,c,e,p,q,_,_=g
    a,b,h,l,o,w,G,T0,T1,T3,T5=C
    H=arb(".20")
    step=arb.pi()/(2*n);ctx.cap=depth
    data=[acb_series([0])for k in range(8)];block=[];dv1=[];dv2=[]
    for j in range(n):
        S,B=acb((j+arb('.5'))*step,H).sin_cos()
        J=p*B**2+q*S**2
        z=profile(J,f,1/m,depth)
        Q=1-z;K=1-J*z;R=z.sqrt()
        U,W=R*B,R*S
        den=1/(Q*K);u0=1/(m*K+J*Q);U1=U*u0;W1=W*u0
        Ut,Wt=-W1*(m*K+q*Q),U1*(m*K+p*Q)
        A=a+Q*(b+h*Q);D=l+Q*(o+w*Q)
        R=Q*U*W1*(p-q)
        angle1=(A*Wt+h*Q*W*R)*den
        angle2=-(D*Ut+w*Q*U*R)*den
        v1=m*U1*(-b-arb('2.5')*h*Q+A*(1/Q+p/K)-Q*h*W**2*(q-p)/K)
        v2=m*W1*(-o-arb('2.5')*w*Q+D*(1/Q+q/K)+Q*w*U**2*(q-p)/K)
        dv1.append(v1);dv2.append(v2)
        for r,s in enumerate((z*K,z,z**2,U*Wt,-(m-1)*U*U1,-(m-1)*W*W1)):data[r]+=s*den
        ls=[]
        for k in (1,-1):
            X=c*U+e*W*k
            y=-e*U+c*W*k;yt=-e*Ut*k+c*Wt
            T=X*(T1+X**2*(T3+X**2*T5))
            lt=yt/(d*d-y*y)
            data[7]+=lt*(d*T*den-y*(T0*den+m*G/Q))/2
            ls.append(lt*d)
        block.append((angle1,angle2,ls[0],ls[1]))
    prim=[]
    realpairs=[p+q for p,q in zip(dv1,dv2)]
    conjpairs=[q-p for p,q in zip(dv1[::-1],dv2[::-1])]
    for j in range(depth):
        seq=[v[j]for v in realpairs]+[v[j].conjugate()for v in conjpairs]
        prim.append(primitive(seq+[-u for u in seq]))
    for j,(l,r,lp,lm)in enumerate(block):
        V=acb_series([x[j]for x in prim]);U=acb_series([x[2*n-1-j].conjugate()for x in prim])
        data[6]+=(l*(V-U)+r*(V+U))/2
        data[7]-=(lp*V-lm*U)/2
    decay=(-arb(".15")).exp()
    error=100*(4*n)*arb("1e20")*decay**(4*n)/(1-decay)**2
    return [[t[j].real/n+arb(0,(error*25000**j).upper()) for t in data] for j in range(depth)]
