import json, math
import numpy as np
from numpy.polynomial.polynomial import Polynomial as poly
from scipy.integrate import quad
from scipy.optimize import brentq
from pathlib import Path
data = json.loads((Path(__file__).resolve().parents[1]/"Paper75/arxiv/anc/coefficients.json").read_text())
p,q,d,r,m = [float(t)for t in data["geometry"].values()]
aa,ab,ac,ba,bb,bc,G,t0,t1,t3,t5 = [float(t)for t in data["omega"]]
c,s=(1-r*r)/(1+r*r),2*r/(1+r*r)
L,A,delta = 1-1/p,1-1/q,q-p
Q,U,W=poly([1-d*d,0,-1]),poly([s*d,c]),poly([-c*d,s])
K=1-p*U**2-q*W**2
T=poly([t0,t1,0,t3,0,t5])
X1,X2=poly([aa,ab,ac]),poly([ba,bb,bc])
P=s*X1(Q)-c*X2(Q)-Q*(W*ac-U*bc)*Q.deriv()/2-G*K.deriv()
num=(P-T.deriv()/m)*Q-(1-1/m)*T*Q.deriv()
def residues(x):
    z0=(2*x)**2*K(x)
    z1=z0*(1/x+K.deriv()(x)/K(x))
    b=num(x)/z0
    return x,b,(num.deriv()(x)-b*z1)/z0
xm,xp=K.roots()
RR=[residues(j)for j in Q.roots()]
RR.extend((u,0,num(u)/(Q(u)**2*K.deriv()(u)))for u in (xp,xm))
wconst=num.coef[6]/K.coef[2]
def H(j,t):
    x=RR[j][0]
    ans=wconst*x+(m-1)*G/Q(x) - RR[j][2]
    for k,(u,b,g)in enumerate(RR):
        if k==j:
            ans+=g*(m*math.log(t/Q(x))-math.log(abs(K.deriv()(x))))
        else:
            ans+=g*math.log(abs(x-u))-b/(x-u)
    return ans

def Hcut(x):
    return wconst*x +m*G/Q(x) +sum(g*math.log(abs(x-u))-b/(x-u) for u,b,g in RR)
def B(x):return (W(x)*X1(Q(x))-U(x)*X2(Q(x))-T(x)/m)/Q(x)
ue=lambda z: max(0.,q*(A-z)/delta)**.5
we=lambda z: max(0.,p*(z-L)/delta)**.5
H1=(m-1)*X1 + poly([0,ab,2.5*ac])
H2=(m-1)*X2 + poly([0,bb,2.5*bc])
ym,yp=map(Q,[xm,xp])
def ep():
    g=lambda z: (z/yp)**m*(H2(z)*ue(z)-H1(z)*we(z))/z**2
    v=quad(g,L,yp,epsabs=1e-12)[0]
    print('ellipse endpoint B(xp),integral,sum',B(xp),v,B(xp)+v)
    return B(xp)+v
pbase=ep()
def model(t):
    x=brentq(lambda x: Q(x)*(-K(x))**(1/m)-t,-.965,-.2)
    b=Q(x)
    a=brentq(lambda a: a*(q*(A-a))**(1/m)-t,.05,.9)
    ut=lambda z: max(0.,(q*(A-z)-(t/z)**m)/delta)**.5
    wt=lambda z: ((p*(z-L)+(t/z)**m)/delta)**.5
    def db(i,z):
        h0,dh,fun=(ue,ut,H2) if i else (we,wt,H1)
        return fun(z)/(z**2*delta*(h0(z)+dh(z)))
    lowW=quad(lambda z:(z/t)**m*H1(z)*we(z)/z**2,L,b)[0]
    wmass=quad(lambda z:db(False,z),b,ym)[0]
    wbase=quad(lambda z:H1(z)/(2*delta*z**2*we(z)),b,ym)[0]
    lowU=quad(lambda z:(z/t)**m*H2(z)*ue(z)/z**2,L,a)[0]
    extr=quad(lambda z:(z/t)**m*H2(z)*ut(z)/z**2,a,b)[0]
    umass=-(quad(lambda z:db(True,z),a,ym)[0]+quad(lambda z:db(True,z),ym,A)[0]*2)
    wall=H(3,t)-Hcut(x)
    ep=pbase*(yp/t)**m
    edge=B(x)/K(x)
    I=wall+edge+ep+umass+extr-lowU+wmass-lowW
    return I, (wall,edge,ep,umass,extr-lowU,wmass-lowW,wmass-wbase,lowW), (x,b,a)
for t in (.112,.114,.1142836,.1146,.116,.12,.2,.55,.59,.62,.634596,.64,.65,.67,.69,.72):
    I,parts,shape=model(t)
    sl=(model(t*1.000001)[0]-model(t*.999999)[0])*5e5
    print(f"t={t:9g} I={I:9.5g} sl/m={sl/m:9.5g} components",*(f"{e:9.6g}" for e in parts), *(f"{e:9.6g}" for e in shape))
