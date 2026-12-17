"""Float screen of the uncut period. Use checkwide.py for ball arithmetic."""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'Paper75'/'arxiv'/'anc'))
import numpy as np
from inputs import inputs
from periods import tangent
from calibration import geometry
from flint import arb, ctx


def setup():
    p,q,d,c,e,m,om,data=inputs()
    ctx.dps=50
    g=geometry(p,q,d,c,e)
    return np.array([float(arb(z)) for z in [p,q,d,c,e,m]+om]+
                    [float(a) for a in data['Y']]+[float(tangent(g,1/arb(m)))])


def columns(S,D,N=1024):
    p,q,d,c,e,m,a,b,h,l,o,w,G,t0,t1,t3,t5=D[:17]
    theta=2*np.pi*np.arange(N)/N
    C,R=np.cos(theta),np.sin(theta)
    J=p+(q-p)*R**2
    Jt=2*(q-p)*C*R
    f=D[-1]+S
    z=-np.expm1(f)/(1+J/m)
    for _ in range(6):
        z+=(np.log1p(-z)+np.log1p(-J*z)/m-f)/(1/(1-z)+J/(1-J*z)/m)
    Q,K=1-z,1-J*z
    Z=K+Q*J/m
    zt=-z*Q*Jt/m/Z
    U=np.sqrt(z)*C
    W=np.sqrt(z)*R
    Ut=U*zt/(2*z)-W
    Wt=W*zt/(2*z)+U
    D1=Q*K
    el=(c*Wt-e*Ut)/(d+c*W-e*U)
    x=c*U+e*W
    tau=(t0+x*(t1+x*x*(t3+x*x*t5)))/D1
    A1=a+Q*(b+Q*h)
    A2=l+Q*(o+Q*w)
    B=Q*(h*W-w*U)
    n=(A1*Wt-A2*Ut+B*zt/2+2*G*(p*U*Ut+q*W*Wt))/D1
    k=((U*a+W*l+2*G*(q-p)*U*W)/Q-1.5*Q*(h*U+w*W)
       +(p*U*A1+q*W*A2+(p-q)*U*W*B)/K)/Z
    fft=np.fft.rfft(k)
    fft[0]=0
    fft[1:]/=1j*np.arange(1,len(fft))
    j=np.fft.irfft(fft)
    F=[z/Q,z/D1,z*z/D1,U*Wt/D1,-(m-1)*U*Wt/(D1*(m*K+p*Q)),
       (m-1)*W*Ut/(D1*(m*K+q*Q)), n*j,el*(tau-j)]
    return np.array([v.mean() for v in F])

if __name__=='__main__':
    D=setup()
    V=np.append(D[17:24],1)
    print('s | M/(2pi) | M/(2pi*s^8*(-f)) | doubled N difference')
    for s in [*np.arange(1,71)/1000,*(-D[-1]-10.**(-np.arange(3,10)))]:
        if s>=-D[-1]: continue
        a=columns(s,D,512)@V
        b=columns(s,D,1024)@V
        print(f'{s:.12g} {a:.8g} {a/s**8/(-D[-1]-s):.8g} {a-b:.3g}')
