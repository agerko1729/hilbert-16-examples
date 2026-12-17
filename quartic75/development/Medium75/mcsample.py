"""Propose dyadic endpoint and polynomial data for independent checking in Lean.

The proposal process uses midpoints where convenient. Only the integer
inequalities checked in Lean enter the formal result.
"""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Paper75'/'arxiv'/'anc'))
import check,chord_slope,chords
from flint import arb,arb_series,ctx
S=2**1200

def scaled(x):
    n=(x*S+arb(1)/2).mid().floor().unique_fmpz()
    if n is None:raise ValueError("precision")
    return int(n)
def prop(g,om,x,b):
    q,m,p=g['q'],g['m'],g['p']
    Q,K,U,W=g['Q'],g['K'],g['U'],g['W']
    bb=arb(b)/S
    f=lambda y:(Q(y)/Q(bb)).log()+(K(y)/K(bb)).log()/m
    df=lambda y:Q.derivative()(y)/Q(y)+K.derivative()(y)/(K(y)*m)
    a=scaled(chords._root(f,df,2*x-bb))
    aa=arb(a)/S
    ctx.cap=350
    X=arb_series([(aa+bb)/2,(bb-aa)/2])
    def at(P,X):
        s=arb_series([0])
        for i in reversed(range(len(P))):s=s*X+P[i]
        return s
    z,k,i,j=map(lambda f:at(f,X),[Q,K,U,W])
    H1=(m-1)*om[0]+m*om[1]*z+(m+arb(3)/2)*om[2]*z**2
    H2=(m-1)*om[3]+m*om[4]*z+(m+arb(3)/2)*om[5]*z**2
    l=K(bb)*(m*(Q(bb)/z).log()).exp()
    u=((q*(1-z)-1+l)/(q-p)).sqrt()
    w=-((1-p*(1-z)-l)/(q-p)).sqrt()
    A1,A2,T=at(g['A1'],z),at(g['A2'],z),at(g['T'],X)
    E=A1*j-A2*i
    F=(m*(E-g['G']*k)-T)/(z*k)
    r=F*(-2*X/z+at(K.derivative(),X)/(m*k))+2*X*((H1*j-H2*i)/k-(H1*w-H2*u)/l)/z**2
    def coefficients(s):
        xs=[scaled(s[i]) for i in range(ctx.cap)]
        while xs and abs(xs[-1])<S//10**256:xs.pop()
        if len(xs)>ctx.cap-8:raise ValueError("Increase the series order")
        return xs
    polys=[coefficients(y)for y in [l,u,w,r.integral()]]
    result=arb(sum(polys[3][1::2]))*(b-a)/S**2
    print("b, integral, lengths",bb.str(8),result.str(5),list(map(len,polys)),flush=True)
    if not abs(result)>arb('2e-192'):raise ValueError("magnitude")
    return [a,b,*polys,1 if result>0 else -1]

def all_samples():
    _,g,m,om,x,_,_=check.get()
    data=[]
    for j,n in enumerate(reversed(chord_slope.centers[1:])):
        lv,rv=[arb(n+k)/10**100 for k in (-1,1)]
        fl,fr=[chord_slope.test(g,x,v).mid() for v in (lv,rv)]
        v=(lv+(rv-lv)*fl/(fl-fr)).mid()
        a,b=chord_slope.endpoints(g,x,v)
        p,q=[prop(g,om,x,scaled(b)+k*(S//10**125))for k in (-1,1)]
        if p[-1]==q[-1]:raise ValueError("sign")
        data.extend([p,q])
    Path("samples.json").write_text(json.dumps(data,separators=(',',':')))
if __name__=='__main__':
    all_samples()
