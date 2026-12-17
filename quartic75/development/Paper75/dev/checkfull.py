from pathlib import Path
import sys, json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'arxiv'/'anc'))
from check import *
def export():
    h,g,m,om,X,t,Y=get()
    chords.circle(g)
    c=periods.jets(h,m,X,om)
    nu=1/m
    ft=g['Q'](X).log()+nu*g['K'](X).log()
    periods.domain(h,om,nu,ft)
    print("Evaluating all eight analytic columns",flush=True)
    rows=periods.columns(h,om,nu,ft,n=10240,depth=12)
    D=[sum(x*y for x,y in zip(row,Y+[arb(1)]))for row in rows]
    Path('fullcache.json').write_text(json.dumps([[y.str(490) for y in x] for x in [c,D,[t]]]),encoding='ascii')
def checks():
    ctx.dps=550
    c,D,(t,)=[list(map(arb,u))for u in json.loads(Path('fullcache.json').read_text())]
    from flint import arb_poly
    z=arb_poly([0,1])
    T=z
    for i in range(4):T=2*T*T-1
    X=(1+z)*t
    scale=-D[8]*t**16/32768
    F=sum(d*X**(2*j)for j,d in enumerate(D))
    F+=sum(d*((-1)**(j+1)*(2*j+3)*arb('.25'))*X**(2*j+1)for j,d in enumerate(c))
    R=-F*(1/scale)-T
    print('scale',scale.str(30),'error upper bound',sum(abs(y)*(j+1)for j,y in enumerate(R)).str(10))
    for j in [0,1,7,8]:print(j,D[j].str(12))
if __name__=='__main__':
    if '--reuse' not in sys.argv:export()
    checks()
