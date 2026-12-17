"""Based on quartic75/development/Alien/finite_contact.py. Requires python-flint."""
from flint import arb, acb, arb_series, acb_series, arb_mat, ctx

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
            assert abs(m)<3000 and abs(m.imag)<arb("0.001")
            v, b, w, e = [acb(arb(0,22),arb(0,22))]*4
        else:
            v,b = moments(r,k,m,False)
            w,e = moments(r,arb(1),m,True)
        return [-W*i for i in (v,A*b,L*A*b)]+[U*i for i in (w,A*e,A*A*e)]+[
            0]+[r**(m-1)*x**i/m for i in (0,1,3,5)]
    return [i-j for i,j in zip(vec(xp),vec(xm))]


def rows(z,domain=False,B=None,terms=12,geom=None):
    """Calibration, odd chord powers 3 through 2*terms+1 and wall tangency."""
    C,D,X,m,a = z
    ctx.cap=2*terms+5
    if B is None:B=arb("57.1693")
    g = geometry(C,a,B,B+D) if geom is None else geom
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
    for j in range(terms+1):
        node,wt = arb.legendre_p_root(terms+1,j,weight=True)
        U = Uc+du*((1+node)/2)
        a = 1+U**2*(q-p)-q
        Q = via
        for _ in range((ctx.cap-1).bit_length()):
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
    jets = [[(b[k]-i[k])/8**k for b,i in zip(arcs,cuts)]for k in range(3,2*terms+2,2)]
    return [calibration(g,m,domain)]+jets, tang, g, Qc.log()+Kc.log()*nu



def col(v):
    return arb_mat([[t]for t in v])
def vec(v):
    return [row[0]for row in v.tolist()]
def mid(v):
    return [x.mid()for x in v]
def norm(M):
    assert all(x.is_finite()for row in M.tolist()for x in row)
    return max(sum((abs(i).upper() for i in row),arb(0)).upper() for row in M.tolist())
def cap(z):
    r,t,g,f=rows(z)
    A=arb_mat([v[:2]+v[3:]for v in r[:10]])
    W=vec(A.solve(col([-v[2] for v in r[:10]]),algorithm='precond'))
    W.insert(2,arb(1))
    u=vec(arb_mat(r[10:])*col(W))
    return [t]+u,g,f,W,norm(A.inv())
