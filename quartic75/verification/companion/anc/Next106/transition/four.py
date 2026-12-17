"""The four intermediate chord pairs of the fixed field."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prime import check,ctx,arb
from flint import arb_poly,arb_series

def jets(g,m,X,N):
    """Formal chord integral on the straight Q segment in chords.tex."""
    ctx.cap=N+5
    s=arb_series
    t=s([0,1])
    q,p,A,L,delta=[g[k]for k in ('q','p','A','L','delta')]
    Q,K,P,T,A1,A2=[s(g[k].coeffs())for k in ('Q','K','P','T','A1','A2')]
    # Series composition with nonzero constant terms by Horner's rule.
    def val(name,u,der=False):
        c=g[name].derivative() if der else g[name]
        v=0
        for a in c.coeffs()[::-1]:v=v*u+a
        return v
    Qc,Kc=g['Q'](X),g['K'](X)
    h=(val('Q',X+t)/Qc).log()+(val('K',X+t)/Kc).log()/m
    x=X+(t*s([-h[k+2]for k in range(ctx.cap-2)]).sqrt()).reversion()
    y,k=val('Q',x),val('K',x)
    wall=((val('P',x)-val('T',x)*(val('Q',x,True)/y+val('K',x,True)/(m*k)))*x.derivative()/(y*k)).integral()
    # Integrate from Qc to Q(x(v)) and take the odd part with reversed sign.
    span=y-Qc
    arc=0*t
    for i in range((N+1)//2):
        r,w=arb.legendre_p_root((N+1)//2,i,weight=True)
        z=Qc+span*((r+1)/2)
        k=Kc*(m*((Qc/z).log()-t**2)).exp()
        dk=-m*k/z
        u=((q*(A-z)+k)/delta).sqrt()
        v=-((p*(z-L)-k)/delta).sqrt()
        du,dv=(dk-q)/(2*delta*u),(p-dk)/(2*delta*v)
        form=val('A1',z)*dv-val('A2',z)*du-z*(A1[2]*v-A2[2]*u)/2-g['G']*dk
        arc+=form*(w/2)/(z*k)
    arc*=span
    return [2*(wall[i]-arc[i])for i in range(3,N+1,2)]

def bound(P,l,r,sign,k=0):
    x,h=(l+r)/2,(r-l)/2
    A=P(arb_poly([x,h]))
    if sign*A[0]-sum(abs(w)for w in A.coeffs()[1:])>arb('.0001'):
        return
    if k>20: raise ValueError((l,r,sign,A[0]))
    bound(P,l,x,sign,k+1)
    bound(P,x,r,sign,k+1)

def main(smoke):
    if not __debug__:raise RuntimeError("Assertions required")
    h,g,m,om,X,a,Y=check.get()
    R=arb('.008')
    check.chords.circle(g,'.008')
    N=25 if smoke else 151
    c=jets(g,m,X,N)
    old=check.periods.jets(h,m,X,om)
    assert all(t.overlaps(w) and t.rel_accuracy_bits()>250 for t,w in zip(c,old))
    if smoke:
        print('Taylor check passed at order 25')
        return
    lead=c[7]
    top=arb('.0021')
    assert lead>arb('1e-20') and top/R<arb('.27')
    tail=4*(N+2)*(top/R)**(N+2)/top**17/lead
    assert tail<arb('1e-12')
    # Small bridge in 6a <= v <= .00001
    cut=arb('.00001')
    P=arb_poly([c[7-i]/lead/a**(2*i) for i in range(8)])
    loss=sum(abs(w)*cut**(2*i)/lead for i,w in enumerate(c[8:],1))
    bound(P-loss,arb(0),arb(1)/36,1)
    # Remaining interval in z=(v/.001)^2
    rest=sum(17*abs(c[7-i])/lead/cut**(2*i)for i in range(1,8))
    assert rest<arb('1e-12')
    P=arb_poly([w*arb('1e-6')**i/lead for i,w in enumerate(c[7:])])
    deriv=17*P+2*arb_poly([0,1])*P.derivative()
    left=arb('.0001')
    for k,z in enumerate(('1','2','3','3.987')):
        mid=arb(z)
        lo,hi=mid-arb('.01'),mid+arb('.01')
        bound(P,left,lo,(-1)**k)
        bound(deriv,lo,hi,(-1)**(k+1))
        left=hi
    bound(P,left,arb('4.41'),1)
    print('Four simple zeros on each side from 6a to .0021. Normalized tail',tail.str(8))

if __name__=='__main__':main('--smoke'in sys.argv)
