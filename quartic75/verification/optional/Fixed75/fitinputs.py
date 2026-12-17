
"""Development solver. The proof takes the rounded inputs as given."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from preinputs import *
import periods as po

def fit():
    ctx.dps=550
    (M,K,r),v,y=fetch('current75.json')
    t,b,a,T=design(K,M,r)
    p,q,d,c,e,m,a,z=inputs('geometry.json')
    g=geometry(p,q,d,c,e)
    w=list(map(arb,a))
    m=arb(m);nu=1/m
    f=po.tangent(g,nu)
    print("computing",t.str(8), "m",m.str(8),flush=True)
    A=po.columns(g,w,nu,f,n=10240,depth=9)
    print("column radius",max(x.rad() for row in A for x in row).str(8),flush=True)
    Y=arb_mat([p[:7] for p in A[:7]]).solve(fc.col([b[2*j]-p[7]for j,p in enumerate(A[:7])]), algorithm="precond")
    z["Y"]=[decimal(k.mid(),510) for k in fc.vec(Y)]
    z["epsilon_power"]=-50000000
    z["ordinary_scale"]=decimal(t.mid(),60)
    f=here/'coefficients.json'
    f.write_text(json.dumps(z,indent=2)+'\n')
    y=list(map(arb,z['Y']))
    for i,row in enumerate(A):
        val=sum(x*k for x,k in zip(row,y+[1]))
        print(i,(val/b[2*i]-1).str(8),flush=True)
        assert abs(val/b[2*i]-1)<arb('1e-13')
    print("coefficients ready", f.stat().st_size)

if __name__=='__main__':fit()
