"""Expand rational inputs to the field of Section 1. Standard library only.

This module does not choose the small parameters or invert the period map.
The inputs must be the perturbed *raw* parameters. See README.md.
"""
from fractions import Fraction as F
from pathlib import Path
import sys,json

def decode(row):
    if 'g' in row:
        raise ValueError('center.json is the reference point, not a field.')
    w,p,q,d,m,eps=(F(row[k])for k in ('w','p','q','d','m','epsilon'))
    if not (q>p>1 and m>1 and 0<w<1 and 0<d<1 and eps>0):
        raise ValueError('Outside the geometric parameter range.')
    c,e=(1-w*w)/(1+w*w),2*w/(1+w*w)
    om=tuple(map(F,row['a']))
    ys=tuple(map(F,row['raw']))
    if len(om)!=11 or len(ys)!=7 or om[2]!=1:
        raise ValueError('Expect eleven pressure coefficients and seven raw controls.')
    return c,e,p,q,d,1/m,eps,om,ys

def value(X,Z,data):
    c,e,p,q,d,nu,t,a,z=data
    x,L=F(X)/Z,F(1)/Z
    y=L-d
    U,W=c*x-e*y,e*x+c*y
    Q,K=1-U*U-W*W,1-p*U*U-q*W*W
    Ks=K+t*(z[4]*U+z[5]*W)
    f1,f2=a[2],a[5]
    A1,A2=a[0]+Q*(a[1]+Q*f1),a[3]+Q*(a[4]+Q*f2)
    chi=z[0]*K+z[1]+z[2]*(1-Q)
    T=a[7]+x*(a[8]+x*x*(a[9]+x*x*a[10]))
    def alpha(du,dw,dx,dy):
        dQ=-2*(U*du+W*dw)
        dK=-2*(p*U*du+q*W*dw)
        dKs=dK+t*(z[4]*du+z[5]*dw)
        om=A1*dw-A2*du-Q*(f1*W-f2*U)*dQ/2-a[6]*dK
        om+=t*(chi*(U*dw-W*du)+z[3]*U*dw-a[10]*x**4*dx+T*dy/L)
        return Ks*dQ+nu*Q*dKs+t*Q*Ks*dy/L-t*z[6]*om
    u,v=alpha(c,e,1,0),alpha(-e,c,0,1)
    return -Z**4*(x*u+L*v),-Z**4*u

def basis(low):
    """Coefficient lists of the Lagrange cardinal polynomials."""
    for i in range(low,low+5):
        h=[F(1)]
        for j in range(low,low+5):
            if i==j:continue
            h=[(a-j*b)/(i-j)for a,b in zip([F(0)]+h,h+[F(0)])]
        yield i,h

def expand(row):
    """List [power of X, power of Z, coefficient in X', coefficient in Z']."""
    params=decode(row)
    A={(i,j):[F(0),F(0)] for i in range(5)for j in range(5)}
    for x,h in basis(0):
        for z,j in basis(1):
            v=value(x,z,params)
            for (k,l),r in A.items():
                for q in (0,1):r[q]+=h[k]*j[l]*v[q]
    if any(any(r)for (i,j),r in A.items() if i+j>4):
        raise ArithmeticError('Unexpected term of degree greater than four.')
    for x,z in [(5,9),(F(-1,7),F(-13,3)),(F(6,11),F(1,2))]:
        v=tuple(sum(x**k*z**l*r[j]for (k,l),r in A.items())for j in (0,1))
        if v!=value(x,z,params):raise ArithmeticError('Interpolation check failed')
    return [[i,j,*A[i,j]]for d in range(5)for j in range(d+1)for i in [d-j]]

def test():
    # Generic rational inputs test degree and interpolation only.
    z=dict(w='1/3',p=2,q=4,d='2/5',m=9,epsilon='1/10',
           a=[5,2,1,4,5,6,-3,1,2,-1,1],raw=[1,2,3,4,5,6,-7])
    v=expand(z)
    assert len(v)==15 and any(c for i,j,c,d in v if i+j==4)
    print("Polynomial expansion test passed. No cycle test on these sample inputs.")

if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1]=='--test':
        test()
    elif len(sys.argv)==2:
        if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
        row=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'),parse_float=F)
        print(json.dumps(expand(row),default=str))
    else:
        raise SystemExit("Usage: python field77.py raw-parameters.json  or  python field77.py --test")
