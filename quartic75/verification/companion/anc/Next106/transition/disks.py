"""Test continuation radii for the sampled central derivative."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prime import check, _root, arb, ctx

class Small(Exception): pass
def need(q):
    if not q: raise Small()

def limits(g,j):
    p,q,L,A,m,Q,K=[g[s]for s in ['p','q','L','A','m','Q','K']]
    H=j+(g['h0'].log()+m*A.log())
    t=(H/m).exp()
    def turn(d,c):
        if (t/c)**m<arb('1e-61'): return c+arb(0,'1e-60')
        return _root(lambda z:d*(z-c)-(t/z)**m,c,1)
    def wall(i):
        a=g['xp' if i==2 else 'xm']
        if (t/Q(a))**m<arb('1e-65'): return g['close'](t,i)[0]
        l,r=(g['X'],a) if i==2 else (a,g['X'])
        return _root(lambda x:(Q(x)/t)**m*K(x)-1,l,r)
    return H,turn(p,L),turn(q,A),wall(3),wall(2)

def radius(g,lim,R):
    """Bound roots and show the four signed radical integrals continue."""
    H,ell,rr,a,b=lim
    p,q,L,A,m,Q,K,xm,xp,xr=[g[s]for s in ['p','q','L','A','m','Q','K','xm','xp','xr']]
    def invert(terms):
        s=abs(sum(d/u for d,u in terms))
        for factor in (arb('1.1'),arb('1.25'),arb('1.5'),arb('1.9')):
            h=R*factor/s
            need(all(h<abs(u) for d,u in terms))
            loss=sum(d*h**2/(2*abs(u)*(abs(u)-h)) for d,u in terms)
            if loss<(factor-1)*R: return h
        raise Small()
    def turn(z,d,c):
        u=(H-m*c.log()+R).exp()/d*2
        if u<arb('1e-5')*c and abs(z-c)<u+arb('1e-59'):
            return (c,u,arb(0),d*u)
        dz=invert([(m,z),(1,z-c)])
        return z,dz,d*(z-c),d*dz
    def wall(x,x0,x1):
        y=Q(x0)
        u=(H-m*y.log()+R).exp()*2/abs(K.derivative()(x0))
        if (u<arb('1e-5') and abs(x-x0)<u+arb('1e-59') and
            (1-u/abs(x1-x0))*(1-u*(2*abs(x0)+u)/y)**m>arb(1)/2):
            x=x0
            dx=u
            k=arb(0)
        else:
            dx=invert([(m,x+xr),(m,x-xr),(1,x-xm),(1,x-xp)])
            k=K(x)
        dz=dx*(2*abs(x)+dx)
        dk=dx*(abs(K.derivative()(x))+abs(K[2])*dx)
        need(abs(x)+dx<arb('.95') and abs(x-x1)-dx>arb('.05'))
        return Q(x),dz,k,dk
    lo=turn(ell,p,L)
    hi=turn(rr,q,A)
    ya=wall(a,xm,xp)
    yb=wall(b,xp,xm)
    for z,dz,k,dk in (lo,hi,ya,yb):
        need(z-dz>arb('.02') and z+dz<2 and dz/z<arb('.3'))
    def bound(small,large,d):
        z,dz,k,dk=small
        y,dy,b,db=large
        # Exponential bound with t=y/z-1
        t=y/z-1
        dt=(dy+(t+1)*dz)/(z-dz)
        if k>dk and b>db:
            e=-((1-dk/k)*(1-db/b)).log()/m
            dt=min(dt,(1+t)*(e.exp()-1))
        mag=m*(k+dk)/((z-dz)*d)
        # For every u in [0,1], bound Re[m k/(d z)(1+u t)^(-m-1)].
        low=t-dt
        need(low>arb('-.1'))
        if mag*(1+min(arb(0),low.lower()))**(-1-m)<arb('.5'):return
        need(k>dk)
        phi=(dk/k).asin()+(dz/z).asin()
        v=arb(1)
        if low>0 and mag>arb('.45'):
            v=min(v,(((mag/arb('.45'))**(1/(m+1))-1)/low).upper())
        if low>0 and mag<arb('.46'):return
        need(phi+(m+1)*v*dt/(1+v*low)<arb('1.57'))
    for y in (ya,yb):
        bound(lo,y,p)
        bound(y,hi,q)

def find_radius(g,j):
    lim=limits(g,j)
    R=arb(512)
    while R>arb('1e-10'):
        try:
            radius(g,lim,R)
            return R
        except Small: R*=arb('.75')
    raise RuntimeError(j)

def main():
    _,g,m,om,X,_,_=check.get()
    ctx.dps=100
    for k in (-2600,-2550,-2430,-2070,-1630,-1550,-1530,-1528,-1520,-1517,-1514,-1480,-1240,-800,-400,-300,-100,-80,-60,-40,-20,-10,-8,-5,-1,3,7,10,12,13):
        R=find_radius(g,arb(k))
        print(k,round(float(R),5))

if __name__=='__main__': main()
