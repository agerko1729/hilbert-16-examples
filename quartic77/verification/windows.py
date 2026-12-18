"""Exact rational sign and derivative margins for the 30 distinct model windows."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from clip import polynomial

ordinary=[(Q(100*j-6,2100),Q(100*j+6,2100))for j in range(1,21)]
inner=[(Q(a-6,2100),Q(a+6,2100))for a in (126,257,426,649,948,1373,2041,3301,6901)]
outer=(Q(89,100),Q(91,100))

def certify(poly,window,margin,sgn):
    l,r=window
    c=(l+r)/2
    h=(r-l)/2
    def val(x):return sum(v*x**k for k,v in enumerate(poly))
    assert sgn*val(l)<-margin and sgn*val(r)>margin
    deriv=[(k+1)*v for k,v in enumerate(poly[1:])]
    b=[sum(comb(k,j)*deriv[k]*c**(k-j) for k in range(j,len(deriv))) for j in range(len(deriv))]
    assert sgn*b[0]-sum(abs(v)*h**k for k,v in enumerate(b[1:],1))>margin

def check():
    if not __debug__:raise RuntimeError("Assertions required")
    p=polynomial()
    a=[3060000*v for v in p]
    b=[Q(0)]*22
    for j in range(1,11):b[2*j+1]=4*(-1)**j*a[2*j-1]/(2*j+1)
    for k,w in enumerate(ordinary):
        certify(a,w,Q(2,10**10)+Q(2,10**6)*w[1]**20,(-1)**(k+1))
    for k,w in enumerate(inner):
        certify(b,w,Q(1,10**6) if w[1]<=1 else 10**7,(-1)**(k+1))
    for D in (3060000,3080000):
        for C in (7200000,7300000):
            # x^21 (C*x^2 - 40D/21) and its derivative.
            l,r=outer
            assert l**21*(C*l*l-Q(40*D,21))<-1000
            assert r**21*(C*r*r-Q(40*D,21))>1000
            assert l**20*(23*C*l*l-40*D)>1000
    print("Model signs and slopes passed on 20 whole and 10 paired windows.")

if __name__=="__main__":check()
