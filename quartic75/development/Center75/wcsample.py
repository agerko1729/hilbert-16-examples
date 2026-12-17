"""Propose panel data for the widest of the short chord tests.
Only the dyadic candidates are exported to the Lean check.
"""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Paper75'/'arxiv'/'anc'))
import check,chord_slope,chords
from flint import arb,arb_series as series,ctx
S=2**1200
unit=2**630

def scaled(x,den=unit):
    n=(x*den+arb(1)/2).mid().floor().unique_fmpz()
    if n is None:raise ValueError("precision")
    return int(n)*(S//den)
def ap(P,X):
    v=series([0])
    for i in reversed(range(len(P))):v=v*X+P[i]
    return v
def poly(s):
    xs=[scaled(s[i])for i in range(ctx.cap)]
    while xs and abs(xs[-1])<S//10**160:xs.pop()
    if len(xs)>ctx.cap-12:raise ValueError("long panel "+str(len(xs)))
    return xs
def propose(g,om,al,br,b):
    Q,K,U,W,m,p,q=[g[s]for s in ['Q','K','U','W','m','p','q']]
    bb=arb(b)/S
    f=lambda y:(Q(y)/Q(bb)).log()+(K(y)/K(bb)).log()/m
    df=lambda y:Q.derivative()(y)/Q(y)+K.derivative()(y)/(K(y)*m)
    a=scaled(chords._root(f,df,al))
    aa=arb(a)/S
    def kval(z):return K(bb)*((Q(bb)/z).log()*m).exp()
    def pt(label,value):return (label,scaled(value))
    def actual(pt):
        op,value=pt
        v=arb(value)/S
        return v if op=="dy" else (Q if op=='q'else K)(v)
    def wall(l,r):
        L,R=actual(l),actual(r)
        d=(R-L)/2
        X=series([(L+R)/2,d])
        z,k,i,j=map(lambda f:ap(f,X),[Q,K,U,W])
        A1,A2,E1,E2=[ap(g[h],z)for h in ['A1','A2','E1','E2']]
        T=ap(g['T'],X)
        F=(m*(A1*j-A2*i-g['G']*k)-T)/(z*k)
        rr=F*(-2*X/z+ap(K.derivative(),X)/(m*k))+2*X*(E1*j-E2*i)/k/z**2
        return [l,r,poly((rr*d).integral())]
    def marker(v):
        return ('k',v[1]) if v[0]=='q' else pt('dy',kval(actual(v)))
    def arc(l,r):
        L,R=actual(l),actual(r)
        d=(R-L)/2
        z=series([(L+R)/2,d])
        k=kval(z)
        u=((q*(1-z)-1+k)/(q-p)).sqrt()
        w=-((1-p*(1-z)-k)/(q-p)).sqrt()
        E1,E2=[ap(g[h],z)for h in ['E1','E2']]
        rr=(E2*u-E1*w)/(z**2*k)
        return [l,r,marker(l),marker(r),poly(k),poly(u),poly(w),poly((rr*d).integral())]
    ctx.cap=450
    def nodes(keys,l,r):
        return [l]+[pt('dy',arb(x))for x in keys.split()]+[r]
    walls=nodes("-.06 -.026 .03",('dy',a),('dy',b))
    arcs=nodes(".92575 .92625 .92662 .92687 .92704 .92715 .92722",('q',b),('q',a))
    wallp=[wall(L,R)for L,R in zip(walls[:-1],walls[1:])]
    arcp=[arc(L,R)for L,R in zip(arcs[:-1],arcs[1:])]
    result=arb(2*sum(sum(p[-1][1::2]) for p in wallp+arcp))/S
    print('wall lengths', [len(p[2]) for p in wallp])
    print('arc lengths', [list(map(len,p[4:]))for p in arcp])
    print('a,b',aa.str(10),bb.str(10),'I',result.str(10))
    for x in arcp:
        for p,sgn in zip(x[5:7],(1,-1)):
            assert sgn*p[0]>=sum(map(abs,p[1:]))
    if not abs(result)>arb('2e-100'):raise ValueError("magnitude")
    return [a,b,wallp,arcp,1 if result>0 else -1]
def samples():
    _,g,m,om,x,_,_=check.get()
    v=arb(chord_slope.centers[0])/10**100
    a,b=chord_slope.endpoints(g,x,v)
    p,q=[propose(g,om,a,b,scaled(b+k*arb("1e-80"))) for k in (-1,1)]
    if p[-1]!=1 or q[-1]!=-1:raise ValueError("sign")
    Path("wide.json").write_text(json.dumps([p,q],separators=(',',':')))
if __name__=='__main__':
    samples()
