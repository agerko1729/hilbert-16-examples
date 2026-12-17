
"""Development script to round the primary parameters."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design75 import *
from calibration import geometry, calibration
from inputs import rational,inputs

def decimal(r,k):
    a=str((r*arb(10)**k+arb('.5')).floor().unique_fmpz())
    assert a!='None'
    sign='-' if a.startswith('-') else ''
    a=a.lstrip('-').rjust(k+1,'0')
    return sign+a[:-k]+'.'+a[-k:]

def make():
    ctx.dps=750
    (M,K,r),v,y=fetch('current75.json')
    t,b,a,T=design(K,M,r)
    def cal(g,m,*rest):
        return calibration(g,m)
    v,y=iterate(v,y,v[3],T,572,cal)
    g,w=unpack(v,y)
    L,A,V,d,c,e,p,q,xp,xm=g
    z={'geometry':{n:decimal(i,525)for i,n in zip((p,q,d,e/(1+c),v[3]),('p','q','d','t','m'))},'omega':[decimal(i,525)for i in w]}
    z['omega'][2]='1'
    f=here/'geometry.json'
    f.write_text(json.dumps(z,indent=2)+'\n')
    ctx.dps=19000
    p,q,d,c,e,m,om,_=inputs('geometry.json')
    g=geometry(p,q,d,c,e)
    row=calibration(g,arb(m))
    a3=(-arb("1e-16000")-sum(a*arb(b)for i,(a,b)in enumerate(zip(row,om))if i!=3))/row[3]
    z['omega'][3]=decimal(a3,16010)
    f.write_text(json.dumps(z,indent=2)+'\n')
    om=inputs('geometry.json')[6]
    ref=sum(k*arb(j)for k,j in zip(row,om))
    print("reference",ref.str(14),f.stat().st_size)
    assert arb('-1.001e-16000')<ref<arb('-.999e-16000')
if __name__=='__main__':
    make()
