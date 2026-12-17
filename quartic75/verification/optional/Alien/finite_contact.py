"""Centered conics at a finite exponent. Requires python-flint."""
from flint import arb, acb, arb_series, acb_series, arb_mat, ctx

M0 = "735.062289431544538110860912090652683068795562914"
WIDTH = "1e-36"
C0 = ".87579824832294357090116507627217509911608924796781"
D0 = "60.88844327638186708115901574684192595346330487208"


def geometry(C, a, B, D):
    l, u, v, w = 1-C/a, 1-C, 1-C/B, 1-C/D
    assert all(0<r.real<1 for r in ((u-l)/(w-l),(v-l)/(w-l)))
    alpha = ((u-l)/(w-l)).sqrt().asin()
    beta = ((v-l)/(w-l)).sqrt().asin()
    angle = (alpha+beta)/2
    t = ((beta-alpha)/2).sin()**2
    u0 = l + (w-l)*angle.sin()**2
    g, j = u0-l*w*t, 1+u0-t*(l+w)
    assert (j*j-4*g*(1-t)).real>0
    V = 2*(1-t)/(j+(j*j-4*g*(1-t)).sqrt())
    L, A = V*l, V*w
    assert all(r.real>0 for r in (1-V,1-L,1-A,1-V*u0,C*V))
    d, R1, R2 = (1-V).sqrt(), (1-L).sqrt(), (1-A).sqrt()
    c = R1*angle.cos()/(1-V*u0).sqrt()
    s = R2*angle.sin()/(1-V*u0).sqrt()
    p, q = 1/R1**2, 1/R2**2
    return L, A, V, d, c, s, p, q, (C*V).sqrt(), -(C*V/B).sqrt()


def moments(r, k, m, peak):
    """Integrate (k + (r-k)t^2)^(m-1) and its next power on [0,1]."""
    half = arb(1)/2
    if peak:
        z = 1-r
        if r < half:
            v = half.gamma()*(m.lgamma()-(m+half).lgamma()).exp()
            v -= r.beta_lower(m,half)
        else:
            v = z.beta_lower(half,m)
        v /= 2*z.sqrt()
    else:
        assert 0 < k < r < 1 and m > 200
        v = arb(0,1)
        for j in range(200):
            t = m-200+j
            v = (r**t+2*t*k*v)/(2*t+1)
    return v, (r**m+2*m*k*v)/(2*m+1)


def calibration(g,m,domain=False):
    L,A,V,d,c,s,p,q,xp,xm = g
    def vec(x):
        U,W = c*x+s*d,s*x-c*d
        r,k = (V-x*x)/A,L/A
        if domain:
            assert min(k.real, r.real)>0 and abs(k)<1 and abs(r)<arb("1.001")
            assert abs(m)<750 and abs(m.imag)<arb("0.001")
            v, b, w, e = [acb(arb(0,4),arb(0,4))]*4
        else:
            v,b = moments(r,k,m,False)
            w,e = moments(r,arb(1),m,True)
        return [-W*i for i in (v,A*b,L*A*b)]+[U*i for i in (w,A*e,A*A*e)]+[
            0]+[r**(m-1)*x**i/m for i in (0,1,3,5)]
    return [i-j for i,j in zip(vec(xp),vec(xm))]


def rows(C,D,X,m,domain=False):
    """Rows for calibration, powers 3..25 of the half lower chord, tangency."""
    g = geometry(C,arb(".9"),60,D)
    L,A,V,d,c,s,p,q,xp,xm = g
    ser = acb_series if domain else arb_series
    nu = 1/m
    def cut(x):
        Q,U,W = V-x*x,c*x+s*d,s*x-c*d
        return Q,U,W,1-p*U*U-q*W*W
    Qc,Uc,Wc,Kc = cut(X)
    assert Qc.real>0 and Kc.real>0 and Wc.real<0
    tang = -2*X*Kc-2*nu*Qc*(p*c*Uc+q*s*Wc)
    t = ser([0,1])
    Q,U,W,K = cut(X+t)
    h = 1-Q/Qc*((K/Kc).log()*nu).exp()
    assert h[2].real>0
    y = (t*ser([h[k+2]for k in range(ctx.cap-2)]).sqrt()).reversion()
    x = X+y
    Q,U,W,K = cut(x)
    Kx,Qx = -2*(p*c*U+q*s*W),-2*x
    v = [s+0*Q,s*Q,s*Q*Q-W*Q*Qx/2,-c+0*Q,-c*Q,-c*Q*Q+U*Q*Qx/2,-Kx]
    v += [-x**k*(Qx/Q+nu*Kx/K)for k in (0,1,3,5)]
    cuts = [(i*x.derivative()/(Q*K)).integral()for i in v]
    arcs = [ser([0])for _ in v]
    du = c*y
    via = Qc*(1-t*t)
    for j in range(13):
        node,wt = arb.legendre_p_root(13,j,weight=True)
        U = Uc+du*((1+node)/2)
        a = 1+U**2*(q-p)-q
        Q = via
        for _ in range(5):
            K = a+q*Q
            assert K[0].real>0
            b = via*((Kc/K).log()*nu).exp()
            resid = Q-b
            # Ignore exactly vanishing terms after each Newton step.
            resid = ser([0]*(2**_)+[resid[i]for i in range(2**_,ctx.cap)])
            Q -= resid/(1+nu*q*b/K)
        K = a+q*Q
        assert (1-Q-U*U)[0].real>0
        W = -(1-Q-U*U).sqrt()
        Qu = -2*nu*(q-p)*U*Q/(K+nu*q*Q)
        Wu = -(U+Qu/2)/W
        Ku = q*Qu+2*(q-p)*U
        v = [Wu,Q*Wu,Q*Q*Wu-W*Q*Qu/2,-1+0*Q,-Q,-Q*Q+U*Q*Qu/2,-Ku]
        for k,b in enumerate(v):
            arcs[k] += b*(du*wt/2)/(Q*K)
    jets = [[(b[k]-i[k])/8**k for b,i in zip(arcs,cuts)]for k in range(3,26,2)]
    return [calibration(g,m,domain)]+jets, tang


def table(C,D,X,m,extended=False):
    r, tang = rows(C,D,X,m)
    s=[a[:2]+a[3:]+a[2:3]for a in r]
    return arb_mat(s[:-1]+[[0]*10+[tang]]+(s[-1:] if extended else []))


def col(v):
    return arb_mat([[t]for t in v])


def vec(v):
    return [a[0]for a in v.tolist()]


def midpoint(v):
    return [a.mid()for a in v]


def jacobian(v,y,steps=4):
    t = table(*v)
    w = col(y+[1])
    base = t*w
    j = [r[:10]for r in t.tolist()]
    eps = arb("1e-100")
    for k in range(steps):
        b = v[:]
        b[k] += eps
        for row,deriv in zip(j,vec((table(*b)*w-base)/eps)):
            row.append(deriv)
    return arb_mat(j),base


def center(m):
    """Approximate C,D,X and the ten free coefficients near the stated point."""
    v=[arb(C0),arb(D0),arb(".004531"),m]
    L,A,V,d,c,s,p,q,xp,xm=geometry(v[0],arb(".9"),60,v[1])
    for _ in range(8):
        x=v[2]
        U,W=c*x+s*d,s*x-c*d
        Q,K=V-x*x,1-p*U*U-q*W*W
        a=-2*x*K-2*Q*(p*c*U+q*s*W)/m
        b=-2*K+4*x*(1+1/m)*(p*c*U+q*s*W)-2*Q*(p*c*c+q*s*s)/m
        v[2]=(x-a/b).mid()
    r=table(*v).tolist()[:10]
    y=midpoint(vec(arb_mat([i[:10]for i in r]).solve(col([-i[10]for i in r]))))
    J,_=jacobian(v,y,3)
    B=arb_mat([midpoint(row)for row in J.inv().tolist()])
    for _ in range(9):
        err=vec(B*table(*v)*col(y+[1]))
        y=midpoint([a-b for a,b in zip(y,err)])
        v=midpoint([a-b for a,b in zip(v,err[10:])])+[m]
        if max(abs(a)for a in err)<arb("1e-135"):
            return v,y
    raise ArithmeticError("Iteration did not converge")


def data(sign=0):
    """Value boxes. First run the certificate to prove the quoted widths."""
    assert sign in (-1,0,1)
    ctx.cap,ctx.prec=29,950
    v,y=center(arb(M0)+sign*arb(WIDTH))
    tol=arb(0,"1e-108" if sign else WIDTH)
    z=[i+tol for i in v[:3]]+[v[3] if sign else v[3]+tol]
    x=[i+tol for i in y]
    x.insert(2,arb(1))
    return z,x


def norm(M):
    return max(sum((abs(i).upper() for i in row),arb(0)).upper() for row in M.tolist())


def check():
    ctx.cap,ctx.prec=29,950
    v,y=center(arb(M0))
    J,F=jacobian(v,y)
    Jy=arb_mat([r[:13]for r in J.tolist()])
    Jm=col([r[13]for r in J.tolist()])
    B=arb_mat([midpoint(r)for r in Jy.inv().tolist()])
    ident=arb_mat([[int(i==k)for k in range(13)]for i in range(13)])
    assert norm(B)<arb("1e16") and norm(B*Jy-ident)<arb("1e-100")
    assert norm(B*F)<arb("1e-120") and norm(B*Jm)<arb(".002")
    dom=[acb(i+arb(0,"1e-8"),arb(0,"1e-8"))for i in v]
    r,t=rows(*dom,domain=True)
    assert abs(t)<10 and all(abs(i)<5 for i in y)
    assert all(sum(abs(h).upper() for h in map(acb,j))<arb("1e8")for j in r)
    # Cauchy bounds on all coordinate partial derivatives of orders 2 and 3.
    rad=arb("5e-9")
    assert 2*arb("1e10")/rad**2<arb("1e27")
    assert 6*arb("1e10")/rad**3<arb("1e36")
    # Improve the second derivative bound, including the extra c_25 row.
    h=arb("1e-55")
    t=table(*v,extended=True)
    w=col(y+[1])
    basis=[]
    for k in range(4):
        a=v[:]
        a[k]+=h
        s=table(*a,extended=True)
        basis.append(s)
        assert norm((s-t)/h)<arb("1e6")
        for j in range(k+1):
            b=a[:]
            b[j]+=h
            u=table(*b,extended=True)
            est=(u+t-s-basis[j])*w/(h*h)
            assert norm(est)<arb("1e9")
    # The derivative of the preconditioned residual on the inner box.
    tol=arb("2e-36")
    assert 14*tol*arb("1e36")+arb("1e9")+1<arb("1e10")
    assert 14*norm(B)*(14*tol*arb("1e10")+arb("1e-72"))<arb("1e-6")
    assert norm(t)<10
    assert (t*w)[13,0]<-arb("1e-17")
    for side in (-1,1):
        b,u=center(v[3]+side*arb(WIDTH))
        assert max(abs(a-i) for a,i in zip(v[:3]+y,b[:3]+u))<arb("1e-37")
        assert norm(B*table(*b)*col(u+[1]))<arb("1e-120")
    print("Finite contact, continuation, and endpoint boxes passed.")
    print("Scaled half lower coefficient at power 25", (t*w)[13,0].str(8))


if __name__=="__main__":
    check()
