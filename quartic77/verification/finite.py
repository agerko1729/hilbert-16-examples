"""Bounds used in specifying the field by finite operations."""
import macro20 as macro
from cert20 import seed
from raw77 import raw
from low20 import inner_slope,ring_slope
from flint import ctx,arb

def check(g=None,y=None):
    if not __debug__:raise RuntimeError('Assertions required')
    if g is None:
        y=[v+arb(0,'1e-110') for v in seed()['y']]
        g=macro.model()
    m,xi=g['m'],g['X']
    om=g["x"]; gg=g["geom"]
    out=raw(gg,m,om,y)
    assert all(abs(y)<50 for y in out) and arb(".5")<out[6]<1
    assert all(abs(y)<5 for y in om)
    assert 0<gg[3]<1 and om[10]<0
    assert arb(".0011")<xi<arb(".0012")
    for k in ("K","Q"):
        assert g[k](arb("0.00115 +/- 0.00005"))>arb(".05")
    assert arb('.015')>g['saddle']>arb('.012')
    assert arb('.04')<g['cutplus']<arb('.06')
    assert g['Q'](xi)*g['K'](xi)**(1/m)>arb('.91')
    assert g['A']*(g['h0']*g['cent'])**(1/m)>arb('.89')
    assert g['cutneg'].log()>arb('-1.836') and g['cent'].log()>arb('-1.01')
    assert g['V']-g['A']>arb('.01') and g['xm']<-arb('.1')
    assert all(abs(g['K'].derivative()(g[k]))>1 for k in ('xp','xm'))
    assert arb('.04')<g['Yp']<1 and arb('.04')<g['Ym']<1
    assert abs(g['wconst'])<arb("1e8")
    for j,(a,b,c) in enumerate(g["RR"]):
        assert abs(b)<arb('1e8') and abs(c)<arb("1e8")
        assert all(abs(a-z[0])>arb('.01')for z in g["RR"][:j])
    assert abs(g["G"])<1
    # Two spare endpoints separate the smallest two pairs from all
    # other brackets. The common endpoint t_min is treated analytically.
    with ctx.workprec(250):
        a,b=arb('1e-6'),arb('3e-9')
        C=g['low'](a)[0]
        J=g['low'](b,n=32768)[1]
        assert C>10**6 and b*J<-arb('.01')
        print('Extra low signs, t=1e-6 central, 3e-9 annular',C.str(5),J.str(5,more=True),flush=True)
        Sc=inner_slope(g,a)
        Sj=inner_slope(g,b)*arb(0).union(b)+ring_slope(g,arb(0),b,32768)
        print('Extra low slopes, central and scaled annular',Sc.str(8),Sj.str(8,more=True),flush=True)
        assert -186000<Sc<-185000 and arb(".005")<Sj<arb(".1")
    print('Enlarged geometry window and raw field controls passed.',flush=True)
if __name__=='__main__':check()
