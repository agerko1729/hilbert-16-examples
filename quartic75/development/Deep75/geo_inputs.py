"""Suggest centers only. RCGeo proves all enclosure and square checks."""
import math
from fractions import Fraction
from read_inputs import frac,S,base

def exact(z):
    a,n=frac(z)
    return Fraction(a,10**n)
p,q,t,d,m=map(exact,'p q t d m'.split())
c=(1-t*t)/(1+t*t)
e=2*t/(1+t*t)
a=p*c*c+q*e*e
b=(q-p)*c*e*d
A=1-1/q
L=1-1/p
disc=a-p*q*d*d
h=math.isqrt(math.floor(S*S*disc))
def val(i):
    x=(b+Fraction(h if i==1 else -h,S))/a
    return math.floor(S*x),math.floor(S*(1-x*x-d*d)/A)
centers={k:val(k)for k in range(2)}
def signed(x):return '(' + ('-' if x<0 else '') + hex(abs(x)) + ')'
out="""import RCBox

/-! # Proposals for the two intersections of the wall with the ellipse -/
namespace EllipseRef
"""
for name,n,digs in [('root',h,5),('c',math.floor(S*L/A),5),('a',math.floor(S*(m-1)),1)]:
    out+=f'\ndef {name}Box : Box := Box.around {signed(n)} (10^{digs})\n'
for j,name,digs in [(0,'x',10),(1,'r',15)]:
    out+=f'\ndef {name}Box (i : Bool) : Box :=\n  Box.around (if i then {signed(centers[1][j])}\n    else {signed(centers[0][j])}) (10^{digs})\n'
out+='\nend EllipseRef\n'
path=base/"RCGeoData.lean"
if not path.exists() or path.read_text("utf8")!=out:
    path.write_text(out,encoding='utf8',newline='\n')
