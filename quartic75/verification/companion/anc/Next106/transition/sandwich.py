"""Recheck the two degree-seven polynomial envelopes in fixed.md."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'Paper75'/'arxiv'/'anc'))
from chord_slope import scaled, floors

def sign_at(x, up):
    margin = F(1,10**17)+F(9,10**5)
    return sum(F(c+up,10**10)*x**(2*i) for i,c in enumerate(floors))+(2*up-1)*margin

def check():
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert len(scaled)==7 and len(floors)==8
    previous=F(0)
    for j,n in enumerate(sorted(scaled)):
        x,y=F(n,10**5),F(n+1,10**5)
        assert previous<x<y<F('5.24')
        previous=y
        for up in (0,1):
            assert (-1)**j*sign_at(x,up)<0
            assert (-1)**j*sign_at(y,up)>0
    print('Both envelopes have exactly one simple root in each of the seven windows.')

if __name__=='__main__': check()
