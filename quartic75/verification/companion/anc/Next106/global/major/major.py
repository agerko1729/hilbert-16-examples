"""Check the lower divided peak contour for the fixed 75-cycle data."""
import sys
from pathlib import Path
import hashlib

from flint import arb as R, acb as C, arb_poly as P, ctx

ANC = Path(__file__).resolve().parents[3] / 'Paper75' / 'arxiv' / 'anc'
sys.path.insert(0, str(ANC))
import check
from late_slope import _root


def data():
    if not __debug__:
        raise RuntimeError("Assertions required.")
    stream = (ANC/'coefficients.json').read_bytes().replace(b'\r\n', b'\n').replace(b'\n', b'\r\n')
    assert hashlib.sha256(stream).hexdigest() == '03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c'
    g = check.get()[1]
    ctx.dps = 65
    assert 735<g['m']<736 and 1<g['p']<2<g['q']<13 and g['delta']>1
    assert abs(g['G'])<6 and abs(g['wconst'])<1 and 1<-g['K'][2]<3
    assert all(abs(b)<1 and abs(c)<20 for _,b,c in g['RR'])
    assert all(sum(abs(x)*2**j for j,x in enumerate(g[name].coeffs()))<20000 for name in ('E1','E2'))
    return g


def amplitude(g, t):
    return g['m']*(R(t)/g['A']).log() - g['h0'].log()


def roots(g, j):
    m, q, A, Q, K, xm, tm, xr = [g[k] for k in ('m','q','A','Q','K','xm','tm','xr')]
    H = j+g['h0'].log()+m*A.log()            # log |h|
    k = lambda z: (H-m*z.log()).exp()
    fun = lambda z: q*(A-z)-k(z)
    crit = A*m/(m+1)
    l = _root(fun, R('.10'), crit)
    eta = R('1e-30')
    if fun(A-eta)>0:
        r = A + R(0,eta)
    else:
        r = _root(fun,crit,A)
    wall = lambda x: -K(x)-k(Q(x))
    a = _root(wall,-xr+R('.04'),tm)
    if wall(xm-eta)>0:
        b = xm + R(0,eta)
    else:
        b = _root(wall,tm,xm)
    assert l<Q(a)<Q(b)<r and g['U'](b)<0 and g['W'](b)<0
    return H,l,r,a,b


def derivative(g, j, tol):
    H,l,r,a,b = roots(g,j)
    m,q,A,p,L,E,F,Q,K = [g[k] for k in ('m','q','A','p','L','E2','E1','Q','K')]
    y,z = Q(a),Q(b)
    def edge(x):
        Y = Q(x)
        d = H-m*Y.log()-(-K[2]*(g['xp']-x)).log()
        return g['H'](x,d,3)-g['G']/Y
    def integral(f):
        v = C.integral(f,0,1,rel_tol=R(tol),abs_tol=R(tol))
        assert v.is_finite() and v.imag.contains(0)
        return v.real/g['delta'].sqrt()
    def anchored(e,x,k):
        d=x-e
        t=d/e
        def fn(u,analytic):
            v=t*u*u
            if abs(v)<R('.001'):
                h=m*(-v).hypgeom_2f1(1,m+1,2)
            else:
                h=(1-(1+v).pow(-m,analytic=analytic))/v
            w=e*(1+v)
            return E(w)/(w*w*(k*t*h-q*d).sqrt(analytic=analytic))
        return abs(d)*integral(fn)
    ky=-K(a)
    def regular(u,analytic):
        w=y+(z-y)*u
        V=p*(w-L)+ky*(y/w).pow(m,analytic=analytic)
        return F(w)/(w*w*V.sqrt(analytic=analytic))
    c=(l+r)/2
    kl,kr=q*(A-l),(H-m*r.log()).exp()
    return (edge(a)-edge(b)+anchored(l,c,kl)+anchored(l,y,kl)
            +anchored(r,c,kr)+anchored(r,z,kr)-(z-y)*integral(regular)/2)


class Small(Exception):
    pass


def need(test):
    if not test:
        raise Small()


def radius(g, limits, Rj):
    H,l,r,a,b=limits
    m,p,q,A,L,Q,K,xr,xm,xp=[g[k] for k in ('m','p','q','A','L','Q','K','xr','xm','xp')]
    need(abs(H)+Rj<3000)
    def invert(terms):
        s=abs(sum(d/u for d,u in terms))
        for fac in ['1.05','1.1','1.2','1.4','1.7']:
            h=R(fac)*Rj/s
            need(all(h<abs(u) for d,u in terms))
            loss=sum(d*h*h/(2*abs(u)*(abs(u)-h)) for d,u in terms)
            if loss<(R(fac)-1)*Rj:
                return h
        raise Small()
    dl=invert([(m,l),(1,l-A)])
    lo=l,dl,q*(A-l),q*dl
    u=2*(H-m*A.log()+Rj).exp()/q
    if u<R('1e-5') and (1-u/A)**m>R('.5') and A-u>A*m/(m+1):
        r,dr=A,u
        hi=A,u,R(0),q*u
    else:
        dr=invert([(m,r),(1,r-A)])
        hi=r,dr,q*(A-r),q*dr
    def wall(x,inner):
        u=2*(H-m*Q(xm).log()+Rj).exp()/abs(K.derivative()(xm))
        if (inner and u<R('1e-5') and xm-u>g['tm'] and
             (1-u/(xp-xm))*(1-u*(2*abs(xm)+u)/Q(xm))**m>R('.5')):
            x,dx,k=xm,u,R(0)
        else:
            dx=invert([(m,x+xr),(m,x-xr),(1,x-xm),(1,x-xp)])
            k=-K(x)
        need(abs(x)+dx<1 and all(t-dx>R('.01') for t in (x+xr,xr-x,xp-x)))
        return Q(x),dx*(2*abs(x)+dx),k,dx*(abs(K.derivative()(x))+abs(K[2])*dx)
    y,z=wall(a,False),wall(b,True)
    for v,dv,_,_ in (lo,hi,y,z):
        need(v-dv>R('.05') and v+dv<2)
    mid=(l+r)/2,(dl+dr)/2,R(0),R(0)
    def ratio(first,second):
        v,dv,k,dk=first
        w,dw,h,dh=second
        t=w/v-1
        dt=(dw+(1+t)*dv)/(v-dv)
        if k>dk and h>dh:
            e=-((1-dk/k)*(1-dh/h)).log()/m
            dt=min(dt,(1+t)*(e.exp()-1))
        return t,dt
    def lower(endpoint):
        t,dt=ratio(lo,endpoint)
        need(t>dt)
        kmin=q*(A-l-dl)
        dmax=min((t+dt)*(l+dl),endpoint[0]-l+dl+endpoint[1])
        need(kmin*(1-(1+t-dt)**(-m))-q*dmax>R('1e-8'))
    def upper(endpoint):
        d=r-endpoint[0]
        dd=dr+endpoint[1]
        T=(d+dd)/(r-dr)
        need(d>dd and T<1)
        need(q*(d-dd)-(hi[2]+hi[3])*((1-T)**(-m)-1)>R('1e-8'))
    lower(mid)
    lower(y)
    upper(mid)
    upper(z)
    t,dt=ratio(y,z)
    u=t-dt
    k,dk=y[2:]
    flow=p*min((y[0]-y[1]-L).lower(),(z[0]-z[1]-L).lower())
    need(u>0 and flow>R('.01'))
    if k+dk<flow/2:
        return
    need(k>dk)
    V=min(R(1),(((2*(k+dk)/flow)**(1/m)-1)/u).upper())
    need((dk/k).asin()+m*V*dt/(1+V*u)<R('1.57'))


def find_radius(g,j):
    lim=roots(g,j)
    h=R(512)
    while h>R('1e-10'):
        try:
            radius(g,lim,h)
            return h
        except Small:
            h *= R('.80')
    raise ValueError(('radius',j))


switches = [
    ('-270.01425', '2e-7'), ('-76.76028', '1e-9'),
    ('-31.02834', '1e-10'), ('-14.38068', '3e-11'),
    ('-6.85552', '2e-11'), ('-3.17214', '4e-11'), ('-1.51101', '5e-10')]


def segments(lo, hi):
    s = -1
    tiny = R('1e-16')
    for j,b in switches:
        c, b = R(j), R(b)
        x, y, u, v = [c+R(d) for d in ('-.10','-.05','-.004','.004')]
        assert lo < x < y < u < v < hi
        yield lo,x,s,tiny
        yield x,y,s,b
        yield y,u,s,tiny
        yield u,v,0,b
        s, lo = -s, v
    yield lo,hi,s,tiny


def boxes(g, parts, verify):
    from low_slope import middle_tests, reference
    from late_slope import MAJOR, geometry, integral
    assert len(MAJOR)==6 and len(parts[::4])==8
    with ctx.workprec(380):
        b = [(R(x), R('1e-11')) for i,x,_ in middle_tests if i<0]
        b += [(R(x), R('1e-17')) for x in MAJOR]
        assert len(b)==8
        for i, ((x,d),(l,h,s,_)) in enumerate(zip(b,parts[::4])):
            for u in (-1,1):
                t=x+u*d
                j=amplitude(g,t) if i<2 else t
                assert l<j<h
                if verify:
                    if i<2:
                        # Uses the same bound as low_slope.middle in Paper75.
                        v=g['middle'](t,-1)+reference(g,t)
                    else:
                        v=integral(g,-1,geometry(g,-1,j),tol='1e-83')
                    assert -u*s*v>R('1e-32')
    if verify:
        print("Sixteen published pressure endpoints passed.",flush=True)


def interpolate(g, l, r, n, tol):
    values = [C(derivative(g,(l+r+(r-l)*(R.pi()*j/n).cos())/2,tol)) for j in range(n+1)]
    d = C.dft(values+values[-2:0:-1])
    coeff = [d[k].real / n for k in range(n+1)]
    coeff[0] /= 2
    coeff[-1] /= 2
    err = R('1e15')*R(4)**(-n) + sum(a.rad() for a in coeff)
    while len(coeff)>1 and abs(coeff[-1])<err/1000:
        err += abs(coeff.pop())
    x = P([0,1])
    a, b = P([1]), x
    polynomial = a*coeff[0].mid()
    for c in coeff[1:]:
        polynomial += b*c.mid()
        a,b=b,2*x*b-a
    return polynomial,err


def cover(A,err,l,r,sign,S,depth):
    c,h=(l+r)/2,(r-l)/2
    B=A(P([c,h]))
    t=sum(abs(x) for x in B.coeffs()[1:])+err
    good = (sign*B[0]-t>S if sign else abs(B[0])+t<S)
    if good:
        return
    if depth>28:
        raise ValueError((l,r,sign,S,B[0],t,err))
    cover(A,err,l,c,sign,S,depth+1)
    cover(A,err,c,r,sign,S,depth+1)


def block(g,l,r,parts):
    n,tol = (34,'1e-14') if r<-320 else ((44,'1e-18') if r<-100 else (52,'1e-21'))
    A,err=interpolate(g,l,r,n,tol)
    assert err.is_finite()
    for u,v,s,S in parts:
        if r<u or v<l:
            continue
        a=max(R(-1),((2*u-l-r)/(r-l)).lower())
        b=min(R(1),((2*v-l-r)/(r-l)).upper())
        assert a<=b
        cover(A,err,a,b,s,S,0)
    return n+1


def blocks(g,l,e):
    while True:
        step=R('.92')*find_radius(g,l)
        while True:
            last=l+step>e
            r=e if last else (l+step).mid()
            try:
                radius(g,roots(g,(l+r)/2),R('1.065')*(r-l))
                break
            except Small:
                step*=R('.88')
                assert step>R('1e-10')
        assert l<r
        yield l,r
        if last:
            return
        l=r


def run(mode):
    assert mode in ('','--smoke','--disks')
    g=data()
    start,end=amplitude(g,'.110'), R('-1.295')
    assert start>-1600 and R('-1.29522955479054396')<end<g['cutneg'].log()
    parts=list(segments(start,end))
    boxes(g,parts,not mode)
    n=total=0
    for l,r in blocks(g,start,end):
        if mode=='--smoke' and not any(l<=R(t)<=r for t in ('-1557','-270.01','-7','-1.51','-1.296')):
            continue
        if mode!='--disks':
            total+=block(g,l,r,parts)
        n+=1
        if mode=='--smoke' or not n%10:
            print(n,l.str(10),r.str(10),total,flush=True)
    assert mode!='--smoke' or n==5
    print(mode or 'Full cover',n,'blocks',total,'nodes',flush=True)


if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else '')
