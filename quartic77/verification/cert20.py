"""Certify a real solution with 20 vanishing coefficients. Uses python-flint."""
from pathlib import Path
import json,sys
from form20 import *
import integral20 as it
here=Path(__file__).parent

def seed():
    ctx.prec=1080
    return {k:list(map(arb,v))for k,v in json.loads((here/'center.json').read_text()).items()}

def dom(v):
    u,g,f,w,K=cap(v)
    print("Pressure inverse bound",K.str(9))
    h=arb(0,'1e-9');z=[acb(t+h,h)for t in v]
    Bwide=acb(arb("57.1693")+h,h)
    rows0,t,b,ff=rows(z,domain=True,B=Bwide)
    assert all(sum(abs(acb(x)).upper()for x in r)<1000 for r in rows0)
    n=max(sum(abs(acb(x)).upper()for x in r)for r in rows0)
    print("Raw pressure domain",n.str(8),flush=True)
    assert abs(t)<10 and K<arb("3e13") and n<1000
    # Radius 1e-30 for pressure elimination. Bound the change of the
    # entire contact matrix along coordinate lines by Cauchy's inequality.
    delta=5*11*arb("1e-30")*1000/arb("5e-10")
    assert K*delta<arb(".01") and 2*K*delta*5 < 1
    h=arb(0,'1e-29');z=[acb(t+h,h)for t in v]
    C,D,X,m,a=z
    B=acb(arb('57.1693')+h,h)
    g=geometry(C,a,B,B+D)
    assert all(abs(t)<12 for t in g)
    _,_,V,d,c,e,p,q,_,_=g
    f=(V-X*X).log()+(1-p*(c*X+e*d)**2-q*(e*X-c*d)**2).log()/m
    assert all(abs(t)<5 for t in w)
    it.domain(g,z,f)

def evaluate(v,Y):
    a,g,f,w,_=cap(v)
    assert all(abs(t)<6 for t in w)
    R=it.matrix(g,w,v[3],f)
    values=vec(arb_mat(R)*col(Y+[1]))
    return a[:2]+values[:10],R,a[2],values[10],g,w

def certify():
    if not __debug__:raise RuntimeError("Assertions required")
    data=seed()
    v,Y=data['v'],data['y']
    assert all(abs(t)<4 for t in Y)
    dom(v)
    F,A,c23,d10,g,w=evaluate(v,Y)
    print("Residual",norm(col(F)).str(6),"D10",d10.str(10),"c23",-2*float(c23.mid())*8**23,flush=True)
    J=[]
    h=arb('1e-172')
    for k in range(5):
        print("Differentiating coordinate",k,flush=True)
        b=v[:];b[k]+=h
        R=evaluate(b,Y)[0]
        J.append([(a-r)/h for a,r in zip(R,F)])
    for k in range(7):J.append([0,0]+[a[k] for a in A[:10]])
    D=arb_mat(J).transpose()
    inverse=arb_mat([mid(row) for row in D.tolist()]).inv()
    U=arb_mat([mid(row) for row in inverse.tolist()])
    I=arb_mat([[int(i==j)for i in range(12)]for j in range(12)])
    normU=norm(U)
    # Coefficients, including c23 and D10, are holomorphic and bounded by
    # 1e70 on the radius 1e-30 polydisc. Use radius 5e-31 for Cauchy.
    assert 1000*arb("1e20")*25000**10<arb("1e70")
    rad=arb("1e-170")
    rho=arb("5e-31")
    first=arb("1e70")/rho
    hess=2*arb("1e70")/rho**2
    lipschitz=norm(I-U*D)+12*normU*hess*(12*rad+h)
    err=norm(U*col(F))
    print("Inverse norm",normU.str(6),"Lipschitz bound",lipschitz.str(6),
           "Newton correction",err.str(6),flush=True)
    assert normU<arb("1e18") and lipschitz<arb(".01") and err<arb("1e-186")
    assert -2*c23*8**23>7000000 and -c23>12*rad*first+arb("1e-15")
    d=d10+arb(0,(12*rad*first).upper())
    c=-2*(c23+arb(0,(12*rad*first).upper()))*8**23
    assert 3060000<d<3080000 and 7200000<c<7300000
    assert all(abs(t-x)+12*6*rad/rho<arb("1e-125") for t,x in zip(w,data["a"]))
    assert all(abs(t-x)+12*12*rad/rho<arb("1e-125") for t,x in zip(g,data["g"]))
    assert Y[6]>rad+arb(".5")
    w=[q+arb(0,"1e-125")for q in data['a']]
    g=[q+arb(0,"1e-125")for q in data['g']]
    m=v[3]+arb(0,"1e-125")
    for j in range(2):
        t=g[j]*m/(m+1)
        E=(m-1)*w[3*j]+m*t*w[3*j+1]+(m+arb('1.5'))*t*t*w[3*j+2]
        print("E at axial critical point",j,E.str(9))
        assert abs(E)>arb("1e-10")
    print("Contraction, Jacobian, coefficient signs and solution boxes passed.")

if __name__=="__main__":
    certify()
