"""Check order of the known roots between the derivative switches."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from middle import data, switches, arb,check
from chord_slope import centers

def main():
    g,j0,end=data()
    m=g['m']
    def jx(x):return m*(x/g['A']).log()-g['h0'].log()
    roots=[jx(arb(x)+arb(0,'1e-11'))for i,x,s in check.low_slope.middle_tests if i==1]
    roots.extend(arb(x)+arb(0,'1e-17')for x in check.late_slope.CENTRAL)
    roots.append(g['mxpos'].log()-m*((arb(centers[0])+arb(0,1))/10**100)**2)
    assert len(roots)==len(switches)-1==9
    last=j0
    for (c,t),root in zip(switches,roots+[end]):
        assert last<arb(c)-arb('.1') and arb(c)+arb('.004')<root
        last=root
    assert 1<g['p']<g['q']<13 and arb('.96')<g['xr']<1
    assert 735<m<736 and abs(g['G'])<1
    assert all(sum(abs(c)for c in g[k].coeffs())<10000 for k in ('E1','E2'))
    assert abs(g['wconst'])<1 and 1<abs(g['K'][2])<13
    assert all(abs(s)<20 and abs(t)<1 for _,t,s in g['RR'])
    assert abs(g['h0'].log()+m*g['A'].log())<100
    assert g['xm']+arb('1e-5')<g['X']<g['xp']-arb('1e-5')
    print('Inputs bounded and nine known root windows strictly between switches.')

if __name__=='__main__':main()
