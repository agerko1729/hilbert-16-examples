"""Reconstruct the 77 return intervals and their forward-time stabilities."""
from pathlib import Path
import sys, csv, io
sys.path.insert(0,str(Path(__file__).resolve().parent))
from decimal import Decimal, localcontext
from fractions import Fraction
from collections import Counter
from macro20 import mid, high

def catalogue(integer=False):
    if integer:
        import concrete,windows
        middle,late=concrete.mid,concrete.high
    else:
        middle,late=mid,high
    lowest='1e-12' if integer else '1e-400'
    rows=[]
    indices=Counter()
    def add(name,side,coordinate,left,right,s):
        # s is the sign of dP_i/dF at a clipped or peak crossing.
        # For ordinary central cycles s is sign(dDelta/dF) in positive angle.
        assert s in (-1,1) and Fraction(left)<Fraction(right)
        group=('U' if side>0 else 'L')+('C' if name.startswith('central') else 'B')
        indices[group]+=1
        rows.append([group+str(indices[group]).zfill(2),name,side,coordinate,left,right,
                     'attracting' if s==1 else 'repelling'])
    def pm(x,h):
        with localcontext() as c:
            c.prec=60
            return str(Decimal(x)-Decimal(h)),str(Decimal(x)+Decimal(h))
    for side in (1,-1):
        name="central_divided"
        add(name,side,"t",lowest,'1e-6',side)
        add(name,side,"t",'.0032','.0041',-side)
        for i,s,x in middle:
            if i==1:add(name,side,"t",*pm(x,'1e-14'),-side*s)
        for i,whole,s,x in late:
            if i==1:add(name,side,"j",*pm(x,'1e-18'),-side*s)
        # v decreases as F increases. List the windows in decreasing v.
        add(name,side,"v/sqrt(lambda)",*(windows.outer if integer else ('.5','1')),-side)
        b='.04 .10 .18 .28 .42 .6 .9 1.5 3 5'.split()
        for k in range(8,-1,-1):
            add(name,side,"v/lambda",*(windows.inner[k] if integer else (b[k],b[k+1])),side*(-1)**k)
        if side==1:
            for k in range(20):
                bracket = windows.ordinary[k] if integer else (str(2*k+1)+"/42",str(2*k+3)+"/42")
                add("central_whole",side,"u/lambda",*bracket,(-1)**(k+1))
    for side in (1,-1):
        add("annular",side,"t",lowest,'3e-9',-side)
        add("annular",side,"t",'4e-9','4e-8',side)
        add("annular",side,"t",'.0032','.0041',-side)
        if side<0:
            for i,s,x in middle:
                if i==-1:add("peak_divided",side,"t",*pm(x,'1e-14'),s)
        for i,whole,s,x in late:
            if i==-1 and bool(whole)==(side>0):
                # Whole peak on the upper side is the opposite of the
                # lower whole test in disks20.integral.
                add("peak_whole" if whole else "peak_divided",side,"j",
                    *pm(x,'1e-18'),-side*s)
    assert indices==dict(UC=41,LC=21,UB=4,LB=11)
    assert Counter(row[-1] for row in rows)==dict(attracting=39,repelling=38)
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator="\n")
    writer.writerow(["id","family","sign_Z","coordinate","lo","hi","stability"])
    writer.writerows(rows)
    return buf.getvalue()

def check(integer=False):
    name="integer77.csv" if integer else "cycles77.csv"
    assert catalogue(integer)==Path(__file__).with_name(name).read_text(encoding='utf-8')
    print(f"77 return brackets in {name}, 39 attracting and 38 repelling.")

if __name__=='__main__':
    print(catalogue('--integer' in sys.argv),end='')
