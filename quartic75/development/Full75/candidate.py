"""Generate approximate period polynomials. Only independent residual checks
can certify them. No floating-point data or interpolation theorem is trusted.
"""
import argparse
import gzip
import json
from math import factorial
from pathlib import Path
import sys
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
from projective import Level, R, ctx, info


GRID = [-128, -70, -39, -14, 14, 56, 128]


def quant(x, bits):
    m,e = map(int,x.mid().man_exp())
    e += bits
    if e >= 0:
        return m << e
    return (m+(1 << (-e-1))) >> -e


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def weights(n):
    s = factorial(n-1)
    cols = []
    for i in range(1,n+1):
        c,d=[1],1
        for j in range(1,n+1):
            if j==i:
                continue
            d*=i-j
            c=[a-j*b for a,b in zip([0]+c,c+[0])]
        assert s % d == 0
        cols.append([v*(s//d) for v in c])
    return s,list(zip(*cols))


def interpolate(X,w,den):
    """Return outer rows in increasing w-degree. Each row stores local
    angular coefficients in increasing degree, in units of 2^-bits."""
    n=max(map(len,X))
    X=list(zip(*(r+[0]*(n-len(r)) for r in X)))
    return trim([trim([(sum(a*b for a,b in zip(k,y))+den//2)//den for y in X]) for k in w])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",default="candidate.json.gz")
    p.add_argument("--degree",type=int,default=1504)
    p.add_argument("--nodes",type=int,default=16)
    p.add_argument("--bits",type=int,default=2240)
    p.add_argument("--dps",type=int,default=830)
    a=p.parse_args()
    ctx.dps,ctx.cap=a.dps,a.degree
    begin=perf_counter()
    nodes=[]
    bits=a.bits+120
    for i in range(1,a.nodes+1):
        params,panels,period=Level(2*R(i).sqrt()-1).period(
            6,False,[R(e)/GRID[-1] for e in GRID],quiet=True)
        entries=[[quant(v,bits)] for v in params]
        for triple in panels:
            entries+= [trim([quant(v,bits) for v in ps.coeffs()]) for ps in triple]
        nodes.append(entries)
        print(i,info(period),round(perf_counter()-begin,1),flush=True)
    den,ww=weights(a.nodes)
    out=[interpolate(x,ww,den<<120) for x in zip(*nodes)]
    names=["b","V","beta","rho"]
    names+=[k+str(i) for i in range(len(GRID)-1) for k in ("lam","A","F")]
    with gzip.open(a.out,"wt",compresslevel=3) as f:
        json.dump(dict(bits=a.bits,grid=GRID,models=dict(zip(names,out))),f,separators=(",",":"))
    print("file bytes", Path(a.out).stat().st_size)
    print("significant bits",sum(abs(m).bit_length() for rows in out for row in rows for m in row))
    print("seconds",round(perf_counter()-begin,1))


if __name__=="__main__":
    main()
