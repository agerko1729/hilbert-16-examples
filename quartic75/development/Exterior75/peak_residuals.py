"""Propose dyadic moment certificates for the seven late peak windows.

The auxiliary cubic interpolation of Q has zero derivative at both
turns. One decreasing scalar power then suffices for the whole arc.
Run with python -I -B peak_residuals.py [indices] [--emit].
This script uses Arb. Its derivative conclusions assume the indicated
analytic error and second derivative bounds.
"""
from pathlib import Path
from argparse import ArgumentParser
import sys
import json

base = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(base/'Late75'))
from residuals import (P,S,arb,ctx,rad10,abssum,dyadic,num,coeff,primitive,
    sample,eval_quad,wall_model,integral,geometry,get,_root)
from late_slope import FULL,MAJOR


def zAt(b,a,s):
    return b-(b-a)*s*s*(3-2*s)


def panel(g,b,a,tau,l,h,symmetric,cap,tol,jtol):
    m,p,q,D=(g[k] for k in ('m','p','q','delta'))
    x0,dx=(h+l)/2,(h-l)/2
    ctx.cap=cap
    s=S([x0,dx])
    t=s*(1-s)
    z=zAt(b,a,s)
    J=((z/b).log()*m).exp()
    k=tau/J
    v=((q*(1-z)-1-k)/(D*t*t)).sqrt()
    w=((1-p+p*z+k)/D).sqrt()
    u0=eval_quad(g['E2'],z)*t*v
    u1=2*u0 if symmetric else u0+eval_quad(g['E1'],z)*w
    f=6*dx*(b-a)*t*J*u1/(z*z)
    J=sample(J,jtol)
    v,w,f=(sample(y,tol) for y in (v,w,f))
    if not (2*v[0]-abssum(v)>arb('.001') and abssum(v)<100 and
            2*w[0]-abssum(w)>arb('.01') and abssum(w)<2):
        return None
    s=P([x0,dx])
    t=s*(1-s)
    z=zAt(b,a,s)
    jres=z*J.derivative()+6*m*dx*(b-a)*t*J
    ures=J*(D*t*t*v*v-q*(1-z)+1)+tau
    wres=J*(D*w*w-1+p-p*z)-tau
    u0=g['E2'](z)*t*v
    u1=2*u0 if symmetric else u0+g['E1'](z)*w
    fres=z*z*f-6*dx*(b-a)*t*J*u1
    if not (abssum(jres)<jtol and abssum(ures)<tol and
            abssum(wres)<tol and abssum(fres)<tol):
        return None
    F=f.integral()
    size=sum(y.length() for y in (J,v,w,f))
    wit=dict(h=num(h),j=coeff(J),v=coeff(v),w=coeff(w),f=primitive(f))
    return J(-1),J(1),F(1)-F(-1),size,wit


def panels(g,b,a,tau,l,h,symmetric,cap,tol,jtol,depth=0):
    assert depth<16
    data=panel(g,b,a,tau,l,h,symmetric,cap,tol,jtol)
    if data:
        yield data
    else:
        mid=(l+h)/2
        for lo,hi in [(l,mid),(mid,h)]:
            yield from panels(g,b,a,tau,lo,hi,symmetric,cap,tol,jtol,depth+1)


def test(g,b,full,cap,digits):
    m,q,p,Q,K=(g[k] for k in ('m','q','p','Q','K'))
    tau=q*(1-b)-1
    rel=tau*(b/g['A'])**m
    eq=lambda t: -K(t)*(Q(t)/b)**m-tau
    l0=_root(eq, -arb('.4'),g['tm'])
    r0=_root(eq, g['tm'],g['xm'])
    a0=_root(lambda z: (q*(1-z)-1)*(z/b)**m-tau, arb('.8'),m*g['A']/(m+1))
    a,l,r=map(dyadic,(a0,l0,r0))
    sr,sl=(dyadic(_root(lambda s: zAt(b,a,s)-Q(x),0,1)) for x in [r,l])
    fmt=lambda v: '%.8g'%float(v)
    print(' a,b,l,r,sr,sl:',*map(fmt,(a,b,l,r,sr,sl)),flush=True)
    assert arb('.82')<a<arb('.9178') and arb('.9196')<b<arb('.921')
    assert arb('.02')<sr<sl<arb('.97')
    tol=rad10(digits)
    jtol=tau*tol*rad10(5)
    arcs=[]
    marks=[]
    head=arb(1)
    total=arb(0)
    count=terms=0
    for L,H,sym in [(arb(0),sr,True),(sr,sl,full),(sl,arb(1),True)]:
        seq=[]
        for left,right,part,n,wit in panels(g,b,a,tau,L,H,sym,cap,tol,jtol):
            assert abs(left-head)<2*jtol
            head=right
            total+=part
            count+=1
            terms+=n
            seq.append(wit)
        arcs.append(seq)
        marks.append(head)
    assert count<1000
    Jr,Jl,Ja=marks
    for x,s,J0 in [(l,sl,Jl),(r,sr,Jr)]:
        assert abs(Q(x)-zAt(b,a,s))<tol
        assert abs(K(x)*J0+tau)<tol*tau/4
    assert abs((q*(1-a)-1)*Ja-tau)<tol*tau/4
    wall,nw,d,pw=wall_model(g,tau,l,r,tol)
    assert (wall+arb(0,tol*10**9)).overlaps(tau*(g['H'](r0)-g['H'](l0)))
    boundary=wall+Jr*g['B'](r)-Jl*g['B'](l)
    value=(-total if full else boundary+total)+arb(0,tol*10**19)
    ref=(-tau if full else tau)*integral(g,-1,(rel,a0,b,l0,r0),full,tol='1e-170')
    assert value.overlaps(ref) and not value.contains(0), (value,ref)
    witness=dict(b=num(b),a=num(a),l=num(l),r=num(r),sr=num(sr),sl=num(sl),c=d,
                 wall=pw,arcs=arcs,digits=digits)
    print(' N',value.str(8),'tau',tau.str(5),'panels',*[len(a) for a in arcs],
          'coefficients',terms,'wall',nw,flush=True)
    return tau,value,witness


def refine(g,j,full):
    j=arb(j)
    for _ in range(3):
        pars=geometry(g,-1,j)
        v=integral(g,-1,pars,full,tol='1e-180')
        s=integral(g,-1,pars,full,derivative=True,tol='1e-100')
        j=(j+v/(s+v)).mid()
    return j


def run(g,index,cap):
    full=(index==0)
    ctx.dps=310
    j=refine(g,FULL[0] if full else MAJOR[6-index],full)
    _,_,b,_,_=geometry(g,-1,j)
    tau=g['q']*(1-b)-1
    width,digits=[(52,90),(52,90),(52,90),(52,90),(58,98),(65,112),(84,150)][index]
    d=tau*rad10(width)/g['q']
    print(f'Window {index}, width exponent {width}, digits {digits}',flush=True)
    tests=[test(g,dyadic(x),full,cap,digits) for x in (b+d,b-d)]
    lo,hi=tests
    assert lo[1]*hi[1]<0
    delta=(hi[0]/lo[0]).log()
    secant=(hi[1]-lo[1])/delta
    assert abs(secant)>10**35*delta+rad10(43)
    print(' secant in log-tau',secant.str(8),flush=True)
    return [row[-1] for row in tests]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    parser=ArgumentParser()
    parser.add_argument('index',type=int,nargs='*',choices=range(7))
    parser.add_argument('--cap',type=int,default=112)
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    g=get()[1]
    for i in args.index or range(7):
        rows=run(g,i,args.cap)
        if args.emit:
            path=Path(__file__).with_name('peak%d.json'%i)
            path.write_text(json.dumps(rows,separators=(',',':')),encoding='utf-8')
