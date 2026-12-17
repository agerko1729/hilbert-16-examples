
"""Development solver for rational inputs, distinct from the interval verification."""
import sys
import json
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path[:0]=list(map(str,[here,here.parent/'Twist',here.parent/'Alien']))
import finite_contact as fc
import ordinary75 as oc
from flint import ctx, arb, arb_mat, arb_poly, arb_series
ctx.dps=240
r0=arb("1e-6")
def design(K,M,r):
    z=arb_poly([0,1]);P0,P1=arb_poly([1]),z-1
    for j in range(2,17):
        P0,P1=P1,2*(z-1)*P1-P0
    W=K*(z-r)*(z-2*r)*(z-3*r)*(z-4*r)
    t=17*W[0]/(64*M)
    b=[-M*P1[i]*t**(16-i)/(1<<15) for i in range(17)]
    assert b[15]>0
    a=[4*(-1)**(j//2)*b[j-2]/j for j in range(3,17,2)]+list(W)
    assert len(a)==12 and (4*b[15]/17-W[0]).contains(0)
    ctx.cap=29
    x=arb_series([0,1])
    v=x*arb_series([0 if i%2 else arb(1)/(1+i//2) for i in range(26)]).sqrt()
    S=sum(c*v**(3+2*i) for i,c in enumerate(a))
    T=[-S[j]/(2*8**j) for j in range(3,26,2)]
    return t,b,a,T

def iterate(v0,y0,m,T,digs=72,cal=fc.calibration):
    ctx.cap=29
    fc.calibration=cal
    v=fc.midpoint(list(v0[:3])+[m]); y=fc.midpoint(y0)
    tgt=fc.col([0]+T[:11]+[0])
    tol=arb(10)**(-digs)
    for i in range(30):
        if not (i%4):
            j,_=fc.jacobian(v,y,3)
            B=arb_mat([fc.midpoint(r)for r in j.inv().tolist()])
        e=fc.vec(B*(fc.table(*v)*fc.col(y+[1])-tgt))
        if max(abs(j)for j in e)<tol:return v,y
        y=fc.midpoint([a-b for a,b in zip(y,e)])
        v=fc.midpoint([a-b for a,b in zip(v,e[10:])])+v[3:]
    raise ValueError("failed to match contact")
def unpack(v,y):
    C,D,X,m=v
    a=fc.midpoint(y[:2]+[arb(1)]+y[2:])
    g=[z.mid() for z in fc.geometry(C,arb(".9"),60,D)]
    return g,a
def solve75(K,M,r,v0,y0,m,n):
    t,b,a,T=design(K,M,r)
    v,y=iterate(v0,y0,m,T)
    sc=(fc.table(*v,extended=True)*fc.col(y+[1]))[13,0]
    K2=(K-2*8**25*(sc-T[-1])).mid()
    g,w=unpack(v,y)
    print("geometry",float(v[0]),float(v[1]),float(v[3]),"Knext",float(K2), "lambda",float(t),flush=True)
    f=oc.tangent(g,1/m)
    d=ctx.prec;ctx.prec=300
    A=[fc.midpoint(row)for row in oc.columns(g,w,1/m,f,n)]
    ctx.prec=d
    Y=arb_mat([p[:7]for p in A[:7]]).solve(fc.col([b[2*j]-p[7]for j,p in enumerate(A[:7])]))
    D7,D8=fc.vec(arb_mat(A[7:])*fc.col(fc.vec(Y)+[1]))
    print("D7 error",(D7-b[14]).str(8,radius=False),"D8",float(D8),"7 coeff norm",float(fc.norm(Y)),flush=True)
    return (D7-b[14]).mid(),-D8.mid(),K2,v,y
def nums(z,n):
    return [a.str(n,radius=False)for a in z]
def save(name,M,K,r,v,y):
    (here/name).write_text(json.dumps({"coeffs":nums([M,K,r],72),"params":nums(v,160),"omega":nums(y,160)},indent=2)+"\n")
def fetch(name):
    z=json.loads((here/name).read_text())
    return [list(map(arb,z[k])) for k in ("coeffs","params","omega")]
def search():
    ctx.cap=29
    ctx.prec=950
    arg=sys.argv[1:]
    if arg and arg[0].endswith(".json"):
        (M,K,r),v,y=fetch(arg[0])
    else:
        v,y=fc.center(arb(fc.M0))
        K,M=arb(3000000),arb(69926)
        r=arb(arg[0]) if arg else r0
    ctx.dps=172
    slope=arb("-13.01")
    m=v[3]
    prev=None
    for j in range(11):
        n=1024 if j<3 else 2048
        err,M2,K2,v,y=solve75(K,M,r,v,y,m,n)
        save('current75.json',M,K,r,v,y)
        if abs(err)<arb("1e-58") and j>=4:return
        if j==0:K=K2
        if j<4:M=M2
        if prev and j>1 and abs(m-prev[0])>arb("1e-49"):
            slope=((err-prev[1])/(m-prev[0])).mid()
            if not -15<slope<-11:slope=arb("-13.01")
        prev=m,err
        m=(m-err/slope).mid()
if __name__=='__main__':search()
