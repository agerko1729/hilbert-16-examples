"""Test the rest of the ordinary band with rigorous angular quadratures."""
import sys
import hashlib
from functools import lru_cache
from pathlib import Path
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ANC = HERE.parents[1]/'Paper75'/'arxiv'/'anc'
sys.path.insert(0,str(ANC))
from inputs import inputs
from periods import tangent
from calibration import geometry
from full_slope import t16, SCALE_FACTOR
from flint import arb, acb, ctx, arb_poly

SHA = '03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c'
I=acb(0,1)


def box(r):
    return arb(0,r.upper())


def disk(r):
    return acb(box(r),box(r))


def setup(dps=160):
    global p,q,d,c,e,m,nu,om,ys,tau,A,F,U,rho,r0
    if not __debug__:
        raise SystemExit('Run without -O.')
    raw=(ANC/'coefficients.json').read_bytes()
    assert hashlib.sha256(raw.replace(b'\r\n',b'\n').replace(b'\n',b'\r\n')).hexdigest()==SHA
    ctx.dps=dps
    p,q,d,c,e,m,om,data=inputs()
    p,q,d,c,e,m=map(arb,(p,q,d,c,e,m))
    om=list(map(arb,om))
    ys=list(map(arb,data['Y']))
    nu=1/m
    tau=tangent(geometry(p,q,d,c,e),nu)
    F=-tau
    U=F.sqrt()
    A=arb(data['ordinary_scale'])
    rho=arb('1.3')
    r0=arb('.034')
    angles.cache_clear()
    assert len(om)==11 and len(ys)==7
    assert all(abs(x)<6 for x in om+ys)
    assert arb('.2')<ys[6]<1 and data['epsilon_power']==-50000000
    assert 1<p<q<arb('12.54') and 0<nu<arb('.0014')
    assert arb('.257')<d<arb('.258') and 0<c<1 and 0<e<1
    assert arb('.0704')<F<arb('.0705') and arb('2e-22')<A<arb('3e-22')


def profile(J,f,complex_node=False,near=False):
    z,j,g=(-f).mid(),J.mid(),f.mid()
    for _ in range(8):
        Q,K=1-z,1-j*z
        zz=(z+(Q.log()+nu*K.log()-g)/(1/Q+nu*j/K)).mid()
        if zz==z:
            break
        z=zz
    if near:
        assert abs(z-arb('.0665'))<arb('.005')
    else:
        assert abs(z)<arb('.074')
    # The mapping is a contraction with ratio < 1/2.
    err=2*abs(1-(f-nu*(1-J*z).log()).exp()-z)
    return z+(disk(err) if complex_node else box(err))


def jbound(h):
    return q+(q-p)*h.sinh()**2


def domain():
    """Complex energy domain, angular strips, and the two poles."""
    global Ajet
    # The ellipse for interpolation, with f = tau + u^2.
    b=U/2
    R=b*(rho+1/rho)/2
    T=b*(rho-1/rho)/2
    assert R-b>arb('.004') and R-b<arb('.005')
    # Along the boundary, use the maximum principle for 1-exp(f).
    # At fixed Re u, Im u on the boundary also gives the worst case
    # for |u| and Re(u^2) throughout the filled ellipse.
    for l in range(4096):
        th=arb.pi()*(l+arb('.5')+box(arb('.5')))/4096
        u=acb(b+R*th.cos(),T*th.sin())
        assert abs(1-(tau+u*u).exp())<arb('.069')
        assert abs(u)<r0 or (u*u).real>arb('.0001')
        assert abs(u)>arb('.004') and abs(F-u*u)>arb('.001')

    # Contraction for the near-tangent family, for complex |u|<=r0.
    j=jbound(arb('.26'))
    assert j<14 and 1-j*arb('.0715')>arb('.047')
    for k in (arb('.047'),arb(2)):
        assert (k.log()+arb('1.25'))**2+(arb.pi()/2)**2<arb('2.55')**2
    E=(tau+nu*arb('1.25')).exp()
    assert abs(1-E-arb('.0665'))+E*((r0**2+nu*arb('2.55')).exp()-1)<arb('.005')
    assert nu*j/arb('.047')<arb('.4')
    # |Q|<1, |z_f| < 1/(1-.4)<1.67.
    # Rouché on periodic strips for the small family.
    alpha=(e/c).atan()
    for st in ('.22','.26'):
        h=arb(st)
        n=2048
        for l in range(n):
            re=arb.pi()*(2*l+1+box(arb(1)))/n
            th=acb(re,h)
            Z=profile(p+(q-p)*th.sin()**2,tau,True,True)
            gap=abs(Z-d*d)+arb('1.67')*r0**2
            # Re sqrt(z) > .247 and d > .257.
            assert d*(h.cosh()+(re-alpha).sin())-2*h.cosh()*gap>arb('1e-5')

    # Common large disc, complex u in the ellipse and |Im theta|<=.09.
    j=jbound(arb('.09'))
    assert j<13 and 1-arb('.074')*j>arb('.065')
    for k in (arb('.065'),arb(2)):
        assert k.log()**2+(arb.pi()/2)**2<arb('3.16')**2
    assert arb('.069')+arb('1.069')*((nu*arb('3.16')).exp()-1)<arb('.074')
    assert arb('1.074')*nu*j/arb('.065')<arb('.3')
    # Real s >= .008, real f<=0. L is away from zero.
    h=arb('.09')
    bound=1-(tau+arb('.008')).exp()+(nu*arb('3.16')).exp()-1
    assert d-h.cosh()*bound.sqrt()>arb('1e-4')
    # For smaller real s>=r0^2 check Re(L)>0 at strip boundary.
    lo=r0**2
    while lo<arb('.008'):
        hi=lo*arb('1.18')
        f=tau+(hi+lo)/2+box((hi-lo)/2)
        n=1024
        for l in range(n):
            th=acb(arb.pi()*(2*l+1+box(arb(1)))/n,h)
            Z=profile(p+(q-p)*th.sin()**2,f,True)
            assert (d+Z.sqrt()*(th-alpha).sin()).real>arb('1e-5')
        lo=hi
    # Degree-15 jet bounds inferred from the Paper75 inner certificate.
    T=t16(arb_poly([-1,1]))
    Ajet=[]
    for l in range(16):
        v=3*(abs(T[l])+9)
        if l>=2:
            v+=A**2*Ajet[l-2]
        Ajet.append((v/F).upper())
    assert jet_bound(A*10**8)<1
    assert jet_bound(arb('.004'))<1
    print('Energy ellipse, angular strips and jet bounds checked.',flush=True)


def jet_bound(u):
    """Upper bound on the absolute divided principal part P_15(u)/u^16."""
    return sum(a*(A/abs(u))**(16-j) for j,a in enumerate(Ajet))


def pole(u,f):
    """Enclose the upper pole and return exp(i theta_p)."""
    def wall(x):
        Q=1-d*d-x*x
        v,w=c*x+e*d,e*x-c*d
        K=1-p*v*v-q*w*w
        assert Q.real>0 and K.real>0
        return Q.log()+nu*K.log()-f,-2*(x/Q+nu*(p*c*v+q*e*w)/K)
    # An accurate abscissa for the tangency, as a Newton seed only.
    x=arb('.0045')
    for _ in range(10):
        _,dx=wall(x)
        x=(x+dx*arb('.45')).mid()
    x=acb(x,u)
    for _ in range(12):
        h,dx=wall(x)
        x=(x-h/dx).mid()
    h,dx=wall(x)
    dr=(4*abs(h/dx)+arb(2)**(2-ctx.prec)).upper()
    xx=x+disk(dr)
    assert abs(1-wall(xx)[1]/dx)<arb('.5')
    assert xx.imag>0
    # U+iW=(c+ie)(x-id), sqrt(z)=sqrt(d^2+x^2).
    z=d*d+xx*xx
    a=acb(c,e)*(xx-I*d)/z.sqrt()
    assert abs(z-arb('.0665'))<arb('.005')
    assert (-arb('.22')).exp()<abs(a)<1
    return a


@lru_cache(None)
def angles(n):
    table=[]
    for j in range(n):
        a=arb(2*j)/n
        C,S=a.cos_pi(),a.sin_pi()
        table.append((C,S,p+(q-p)*S*S,2*(q-p)*C*S))
    return table


def reg_error(n,h):
    return 100*n*arb('1e22')*(-h*n).exp()/(1-(-h).exp())**2


def err(n,near):
    if near:
        return reg_error(n,arb('.26'))+arb('1e14')*(-arb('.13')*n).exp()
    return reg_error(n,arb('.09'))


def ordinary(u,n=None):
    """Ball for M(u^2)/(2 pi) with quadrature error included."""
    assert u>0 and u<U
    near=u<r0
    assert (u<r0 if near else u>r0)
    f=tau+u*u
    if n is None:
        for n in range(512,4097,128):
            if err(n,near)<arb('1e-10')*abs(f)*u**16:
                break
        else:
            raise ValueError('Quadrature requires more nodes.')
    assert n>=512 and n%2==0
    if near:
        v=pole(u,f)
    a,b,h,l,o,w,G,t0,t1,t3,t5=om
    y1,y2,y3,y4,y5,y6,Y=ys
    simple=arb(0)
    ks,ls,ts=[],[],[]
    for C,R,J,Jt in angles(n):
        z=profile(J,f,False,near)
        Q,K=1-z,1-J*z
        Z=K+nu*Q*J
        b2=-nu*Q*Jt/(2*Z)
        rt=z.sqrt()
        V=rt*C
        W=rt*R
        Vt=V*b2-W
        Wt=W*b2+V
        D1=Q*K
        el=(c*Wt-e*Vt)/(d+c*W-e*V)
        if near:
            alpha=v*acb(C,-R)
            el+=(2*alpha/(1-alpha)).imag
        x=c*V+e*W
        T=(t0+x*(t1+x*x*(t3+x*x*t5)))/D1
        A1=a+Q*(b+Q*h)
        A2=l+Q*(o+Q*w)
        B=Q*(h*W-w*V)
        angle=(A1*Wt-A2*Vt+B*z*b2+2*G*(p*V*Vt+q*W*Wt))/D1
        k=((V*a+W*l+2*G*(q-p)*V*W)/Q-3*Q*(h*V+w*W)/2
           +(p*V*A1+q*W*A2+(p-q)*V*W*B)/K)/Z
        simple+=(z*(y1*K+y2+z*y3)+y4*V*Wt
                 +(1-nu)*(-y5*V*Wt/(K+nu*p*Q)+y6*W*Vt/(K+nu*q*Q)))/D1+el*T
        ks.append(k)
        ls.append(Y*angle-el)
        ts.append(T)
    kfft=acb.dft(ks)
    lfft=acb.dft(ls)
    ps=[kfft[j]/acb(0,j) for j in range(1,n//2)]
    r=sum((lfft[-j]*ps[j-1]).real for j in range(1,n//2))*2/n**2
    if near:
        tfft=acb.dft(ts)
        # Independent integer powers avoid iterative interval growth.
        r-=2*sum(((tfft[j]-ps[j-1])*v**j).imag for j in range(1,n//2))/n
    return simple/n+r+box(err(n,near))


def interpolate():
    # Use the analytic interpolation remainder with rho from domain().
    n=720
    B=arb('1e64')
    assert arb('1e20')/arb('.001')/arb('.004')**16+1<B
    h=1/rho
    res=4*B*h**n/(1-h)
    dres=4*B*h**n*(n**2/(1-h) + 2*n*h/(1-h)**2
                     +h*(1+h)/(1-h)**3)
    assert res<arb('1e-13') and dres<arb('1e-7')
    vals=[]
    for k in range(n):
        u=U*(1+(arb(2*k+1)/(2*n)).cos_pi())/2
        v=ordinary(u)/(u**16*(F-u*u))+box(jet_bound(u))
        assert v.rad()<arb('1e-6')
        vals.append(v)
        if k%120==119:
            print('Interpolation nodes',k+1,'/',n,flush=True)
    cfft=acb.dft(vals+list(reversed(vals)))
    coef=[(cfft[k]*(-I*arb.pi()*k/(2*n)).exp()).real/n for k in range(n)]
    coef[0]/=2
    tscore=sum(abs(v)*k**2 for k,v in enumerate(coef))
    norm=sum(abs(v) for v in coef)+res
    dnorm=(tscore+dres)*2/U
    assert norm<arb('1.17e6') and dnorm<arb('2.89e7')
    # Uniform sign by piecewise linear interpolation in angle.
    N=8192
    z=[arb(0)]*N
    z[0]=coef[0]
    for k in range(1,n):
        z[k]=z[-k]=coef[k]/2
    samples=[v.real.upper() for v in acb.dft(z)]
    assert len(samples)==N and all(t.is_finite() for t in samples)
    upper=max(samples)
    high=upper+(2*arb.pi()/N)**2*tscore/8+res
    print('Residual upper bound',high.str(12),'absolute bound',norm.str(12),
          'derivative bound',dnorm.str(12),flush=True)
    assert high<arb('-1110.51')

    # The remaining band from 2 to 10^8 times the contact scale.
    scale=arb(SCALE_FACTOR)/32768
    assert 2<scale<3
    # x in [2,3], z=x-1. T_16(z)>=z^16.
    assert arb('1e-6')*(2**7+1)<arb('.001')
    # x>=3. The degree-16 jet error divided by x^16 is bounded
    # termwise at x=3, via the sum of order-23 binomial coefficients.
    assert scale*arb('1e-6')*4**23/3**16<5
    assert scale*t16(arb(2))/3**16>32
    small=10**8*A
    assert small*(F*dnorm+small*norm+Ajet[15]*A)<1
    # Numerical margins used in RETURN.md.
    assert 999*small**16*arb('1e-45')>arb('1e-400')
    assert 26*(3*A)**16>arb('1e-400')
    assert arb('.999')*scale*A**16>arb('1e-400')
    assert arb('.2')*2*arb.pi()*999*arb('.06')**8/4>arb('1e-8')
    print('M(u^2) < 0 from 2*a through every regular oval up to the center.',
          flush=True)


if __name__=='__main__':
    setup()
    domain()
    for v in ('1e-6','.002','.02','.0339','.0341','.06','.13','.24','.2653895'):
        x=arb(v)
        value=ordinary(x)/((F-x*x)*x**16)
        print(x.str(8),value.str(15),flush=True)
        assert value < -500 and value.rad()<arb('1e-7')
    if '--smoke' not in sys.argv:
        interpolate()
