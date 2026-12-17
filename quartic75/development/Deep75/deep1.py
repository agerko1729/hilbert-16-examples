"""Feasibility test for the first larger central pair.

This script uses the Late75 panel sampler. The assertion about the
secant budget is conditional on a sharper derivative estimate.
"""
from pathlib import Path
import sys
import argparse
import json

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Late75'))
import residuals as c
from flint import arb,ctx,arb_series as S,arb_poly as P


def wall_model(g,tau,a,b,tol):
    m, G, Q, K, num = (g[k] for k in ("m","G","Q","K","num"))
    d = c.dyadic(g['RR'][3][2],1100)
    N = m*num-m*m*G*Q.derivative()*K-d*m*(K.derivative()*Q*Q+m*Q.derivative()*Q*K)
    D = m*Q*Q*K
    ctx.cap=800
    mid,dx = (b+a)/2, (b-a)/2
    s = S([mid,dx])
    fh = c.sample(c.peval(N,s)/c.peval(D,s),tol)
    s = P([mid,dx])
    assert c.abssum(fh*D(s)-N(s)) < tol
    F = fh.integral()
    return tau*dx*(F(1)-F(-1)),fh.length(),c.num(d),c.primitive(fh)

def panels(g,r,tau,lo,hi,sym,cap,tol,jtol,depth=0):
    assert depth<20
    part=c.panel(g,r,tau,lo,hi,sym,cap,tol,jtol)
    if part:
        yield part
    else:
        mid=(lo+hi)/2
        yield from panels(g,r,tau,lo,mid,sym,cap,tol,jtol,depth+1)
        yield from panels(g,r,tau,mid,hi,sym,cap,tol,jtol,depth+1)


def test(g,r,cap,digits):
    m,q,p,Q,K = (g[k] for k in ("m","q","p","Q","K"))
    tau=1-q*(1-r)
    residual=lambda x: (Q(x)/r)**m*K(x)-tau
    a0=c._root(residual,g['xm'],g['X'])
    b0=c._root(residual,g['X'],g['xp'])
    a,b=(c.dyadic(y,1100) for y in (a0,b0))
    u,v=(c.dyadic((1-Q(y)/r).sqrt(),1100) for y in (a,b))
    assert arb('-.117') < a < arb('-.116') and arb('.538') < b < arb('.54')
    assert arb('.014') < u < arb('.015') and arb('.545') < v < arb('.55')
    assert arb('.92') < r < arb('.93') and arb('1e-115') < tau < arb('2e-115')
    assert g['U'](a)<0<g['U'](b) and g['W'](a)<g['W'](b)<-arb('.04')
    assert tau <= K(a) < 2*tau and arb('.60') < K(b) < arb('.614')
    assert Q(b)>arb('.64') and p<arb('1.026') and arb(11)<q-p<arb(12)
    tol=c.rad10(digits)
    jtol=tol*tau*c.rad10(5)
    n=terms=cost=0
    head,value=arb(1),arb(0)
    arcs=[[],[]]
    for lo,hi,sym in [(arb(0),u,True),(u,v,False)]:
        for left,right,part,size,muls,data in panels(g,r,tau,lo,hi,sym,cap,tol,jtol):
            assert abs(head-left)<2*jtol
            head=right
            value+=part
            n+=1
            terms+=size
            cost+=muls
            arcs[0 if sym else 1].append(data)
        if sym:
            ja=head
    jb=head
    assert n<1000
    for x,s,j in ((a,u,ja),(b,v,jb)):
        assert abs(Q(x)-r*(1-s*s))<=tol
        assert abs(K(x)*j-tau)<=tol*tau/4
    wall,ws,d,pw=wall_model(g,tau,a,b,tol)
    N=wall+ja*g['B'](a)-jb*g['B'](b)+value+arb(0,tol*10**13)
    rel=tau*(r/g['A'])**m
    ref=-tau*c.integral(g,1,(rel,0,r,a0,b0),tol='1e-200')
    assert N.overlaps(ref) and abs(N)>c.rad10(160)
    print('tau',tau.str(7),'s',float(-u),float(v),'N',N.str(7),
          'panels',n,'terms',terms,'cost',cost,'wall coefficients',ws,flush=True)
    data=dict(r=c.num(r),a=c.num(a),b=c.num(b),sa=c.num(u),sb=c.num(v),
              c=d,wall=pw,arcs=arcs,digits=digits)
    return tau,N,data


def main(cap):
    _,g,m,*_=c.get()
    ctx.dps=470
    j=m*(arb('.642262595813')/g['A']).log()-g['h0'].log()
    for _ in range(3):
        pars=c.geometry(g,1,j)
        v=c.integral(g,1,pars,tol='1e-185')
        s=c.integral(g,1,pars,derivative=True,tol='1e-70')
        j=(j-v/(s-v)).mid()
    r=c.geometry(g,1,j)[2]
    tau=1-g['q']*(1-r)
    delta=tau*c.rad10(39)/g['q']
    lo,hi=(test(g,c.dyadic(y,1100),cap,186) for y in (r-delta,r+delta))
    width=(hi[0]/lo[0]).log()
    sec=(hi[1]-lo[1])/width
    print('secant N/tau', (sec/tau).str(8), 'width', width.str(6),flush=True)
    assert lo[1]*hi[1]<0
    assert abs(sec)>10**29*hi[0]*width
    return [lo[2],hi[2]]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser=argparse.ArgumentParser()
    parser.add_argument('--cap',type=int,default=192)
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    rows=main(args.cap)
    if args.emit:
        path=Path(__file__).resolve().parent / 'deep1.json'
        path.write_text(json.dumps(rows,separators=(',',':')))
