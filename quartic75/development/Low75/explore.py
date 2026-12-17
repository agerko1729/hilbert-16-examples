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
for x in (xm,xp):print('x,Q,U,W', x,Q(x),U(x),W(x))
sig=RR[2][2]-RR[3][2]
print('residues',RR,'dsigma',sig,'wall(1)',H(2,1)-H(3,1))
def mass(j,t,v):
    C,b,a0,a1,a2=(p,L+delta*v*v/p,aa,ab,ac)if j else(q,A-delta*v*v/q,ba,bb,bc)
    a2*=1+1/(2*(m+1))
    def S(k):
        z=b+k/C
        return ((m-1)*a0/z+m*a1+(m+1)*a2*z)/(C*z+m*k)
    if t<.95*b:return S(0),0.
    u=brentq(lambda x:x+m*math.log((b+math.exp(x)/C)/t),-100,5)
    k=math.exp(u)
    z=b+k/C
    D=(a2-a0/(z*b))/C - (a0/b+a1+a2*b)*math.expm1(-m*math.log1p(k/C/b))/k
    return D,D-S(k)
def masses(j,t):
    v=W if j else U
    y=sum([quad(lambda x:mass(j,t,x)[0],0,v(x),epsabs=1e-9)[0]*s for x,s in [(xm,-1),(xp,1)]])
    z=sum([quad(lambda x:mass(j,t,x)[1],0,v(x),epsabs=1e-7)[0]*s for x,s in [(xm,-1),(xp,1)]])
    return y,z
print('U mass',masses(False,1e-3))
for t in (1.543e-22,1.546e-22,.0022,.0029,.032,.036,.039,.0401,.042,.046,.10,.11,.114,.116,.12):
    u=masses(False,t)
    w=masses(True,t)
    wall=H(2,t)-H(3,t)
    ref=-math.exp(m*math.log(A/t)-math.log(A)-16000*math.log(10))
    print('%12g wall %12.6g W%12.6g dW%12.6g ref%.6g P%12.6g slopem%12.6g' %(t,wall,*w,ref,wall+u[0]-w[0]+ref,sig-u[1]+w[1]-ref))

for t in (.036,.044,.11,.1141,.1142,.11424):
    y=brentq(lambda y:m*math.log(y/t)+math.log(p*(y-L)),L+1e-8,.15)
    v=math.sqrt(p*(y-L)/delta)
    approx=quad(lambda x:mass(True,.002,x)[0],v,W(xp))[0]+quad(lambda x:mass(True,.002,x)[0],v,-W(xm))[0]
    print(t,'k',(t/Q(xp))**m,'Z0',y,'V0',v,'approx',approx,'true',masses(True,t),'margin',H(2,t)-H(3,t)-approx)

for l,r in ((0,0.089995),(.032,.089995),(.041,.09002),(.087,.09002),(.089275,.089995)):
    print(l,r, sum(quad(lambda x:mass(True,.002,x)[0],l,r1)[0]for r1 in (r,.282450 if r==.089995 else .284)))
for t in (.11413,1.544e-22,.044):
    print(t,H(2,t)-H(3,t))
