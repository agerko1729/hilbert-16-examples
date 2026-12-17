"""Sample I'(h) on clipped central ovals. Isolated probes only."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'Paper75'/'arxiv'/'anc'))
import check
from flint import acb,arb,ctx
from late_slope import rad, _root

def derivative(g, f, tol):
    m,p,q,delta,Q,K,U,W,G = [g[s] for s in ('m','p','q','delta','Q','K','U','W','G')]
    t=f.exp()
    A=g['A']
    L=g['L']
    def wall(i):
        a=g['xp' if i==2 else 'xm']
        y=Q(a)
        if (t/y)**m<arb('1e-65'):
            b,_,logdist=g['close'](t,i)
            return b,G/Q(b)-g['H'](b,logdist,i)
        l,r = (g['X'],a) if i==2 else (a,g['X'])
        b=_root(lambda x:(Q(x)/t)**m*K(x)-1,l,r)
        return b,G/Q(b)-g['H'](b)
    a,N1=wall(3)
    b,N2=wall(2)
    y,z=Q(a),Q(b)
    assert z<y and U(b)>0 and W(a)<0
    def turn(d,c):
        if (t/c)**m<arb('1e-61'):
            return c+arb(0,'1e-60')
        return _root(lambda z:d*(z-c)-(t/z)**m,c,1)
    def reg(E,isu):
        def fn(u,analytic):
            v=(t/u).pow(m,analytic=analytic)
            R=q*(A-u)+v if isu else p*(u-L)-v
            return E(u)/(u**2*R.sqrt(analytic=analytic))
        v=acb.integral(fn,z,y,abs_tol=arb(tol),rel_tol=arb(tol))
        assert v.is_finite() and v.imag.contains(0)
        return v.real/(2*delta.sqrt())
    ans=N2-N1
    if U(a)<0:
        ans-=reg(g['E2'],True)+2*rad(g,True,turn(q,A),y,tol)
    else:
        assert U(a)>0
        ans-=reg(g['E2'],True)
    if W(b)>0:
        ell=turn(p,L)
        ans+=rad(g,False,ell,y,tol)+rad(g,False,ell,z,tol)
    else:
        assert W(b)<0
        ans+=reg(g['E1'],False)
    return ans

def scan(full=False):
    if not __debug__: raise RuntimeError('Assertions required')
    h,g,m,om,X,a,Y=check.get()
    f=(g['Q'](X)).log()+g['K'](X).log()/m
    jmax=g['mxpos'].log()
    n=15 if full else 2
    seq=[arb(-k*100)/n for k in range(28*n,n,-1)]
    seq +=[arb(k*5)/n for k in range(-20*n,2*n+1)]
    seq +=[jmax-m*(arb(k)/(250*n))**2 for k in range(16*n,0,-1)]
    sign=prev=0
    for j in seq:
        ctx.dps=110 if j>0 or j<-80 else 140
        F=f+(j-jmax)/m
        I=derivative(g,F,'1e-72'if j>10 else '1e-24')
        assert not I.contains(0),(j,I)
        s=1 if I>0 else -1
        if s!=sign:
            print('new sign',s,'at t,j,v',float(F.exp()),float(j),float((f-F).sqrt()),'previous j',prev,'value',I.str(8),flush=True)
        sign,prev=s,float(j)
    print('Probes',len(seq))

if __name__=='__main__': scan('--full' in sys.argv)
