
"""Read all entries as exact rationals. Use no binary floating-point literals."""
from pathlib import Path
import sys
import json
from flint import fmpz, fmpq
here = Path(__file__).resolve().parent

def rational(s):
    if '.' not in s:
        return fmpq(s)
    x,y = s.split('.')
    return fmpq(fmpz(x+y), fmpz(10)**len(y))

def inputs(name='coefficients.json'):
    data = json.loads((here/name).read_text(encoding='ascii'))
    p,q,d,t,m = [rational(data['geometry'][k]) for k in ('p','q','d','t','m')]
    c,e = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    a = list(map(rational,data['omega']))
    assert c*c+e*e==1 and len(a)==11 and a[2]==1
    return p,q,d,c,e,m,a,data
