"""Evaluate the rational parameters of the integer-exponent quartic in real balls."""
from pathlib import Path
import json, sys
from flint import arb,ctx
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from raw77 import raw

def inputs():
    rec=json.loads((here/'input.json').read_text())
    return {k:arb(int(v))/10**410 for k,v in rec.items()}

def moment(k,v):
    a=b=arb(1)
    for n in range(1,2790):
        prev=a
        b=b*v
        a=(b+2*n*k*a)/(2*n+1)
    return prev,a

def parameters():
    z=inputs()
    m=arb(2789)
    xi,xm,t,d=[z[k] for k in ('xi','xm','w0','d')]
    c=(1-t*t)/(1+t*t);e=2*t/(1+t*t)
    V=1-d*d
    Q=lambda x: V-x*x
    U=lambda x: c*x+e*d
    W=lambda x: e*x-c*d
    bp=m*xi*U(xi)**2-Q(xi)*c*U(xi)
    bq=m*xi*W(xi)**2-Q(xi)*e*W(xi)
    det=U(xm)**2*bq-W(xm)**2*bp
    p=(bq-W(xm)**2*m*xi)/det
    q=(U(xm)**2*m*xi-bp)/det
    xp=2*c*e*d*(q-p)/(p*c**2+q*e**2)-xm
    ell,A=1-1/p,1-1/q
    assert abs(det)>arb('1e-5')
    assert abs(p-z['p'])<arb('1e-402') and abs(q-z['q'])<arb('1e-402')
    assert xm<0<xi<xp and 0<ell<Q(xp)<Q(xm)<A<1
    def base(x):
        r=Q(x)/A
        v,b=moment(ell/A,r)
        w,f=moment(arb(1),r)
        u=r**2788/2789
        return (-W(x)*(z['a0']*v+(z['a1']+ell*z['a2'])*A*b)
                +U(x)*(z['a3']*w+(z['a4']+A*z['a5'])*A*f)
                +u*(z['t1']*x+z['t3']*x**3+z['t5']*x**5)),u
    f,g=base(xp)
    a,b=base(xm)
    t0=(-arb('1e-30000')-(f-a))/(g-b)
    assert g<b and abs(t0-z['t0'])<arb("1e-390")
    om=[z[k] for k in 'a0 a1 a2 a3 a4 a5 g t0 t1 t3 t5'.split()]
    om[7]=t0
    y=[z[k] for k in 'y1 y2 y3 y4 y5 y6 gamma'.split()]
    ge=[ell,A,V,d,c,e,p,q,xp,xm]
    assert all(abs(u)<5 for u in om+y)
    assert all(abs(u)<50 for u in raw(ge,m,om,y)) and arb('.5')<y[6]<1
    return ge,xi,om,y
if __name__=="__main__":
    ctx.dps=500
    ge,xi,om,y=parameters()
    print("p, q, t0",*(a.str(20) for a in (ge[6],ge[7],om[7])))
