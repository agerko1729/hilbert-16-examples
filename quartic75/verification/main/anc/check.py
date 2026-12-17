"""Verify the fixed planar quartic in coefficients.json. Requires python-flint.
Run with python -I -B check.py. The arguments --outer, --inner, --plane
select individual steps. Without arguments all steps run.
"""
from pathlib import Path
import sys, hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from flint import ctx,arb
from inputs import inputs,rational
from calibration import geometry,calibration
import contours
import chords
import periods
import lowcheck
import low_slope, late_slope, chord_slope, full_slope

def get():
    ctx.dps=540
    p,q,d,c,e,m,om,data=inputs()
    y=list(map(rational,data['Y']))
    assert data['epsilon_power']==-50000000
    assert len(y)==7 and y[6]>0 and max(map(abs,y))<5
    h=geometry(p,q,d,c,e)
    om=list(map(arb,om))
    g=contours.model(h,arb(m),om,arb('.0045'))
    X=chords.tangency(g)
    g=contours.model(h,arb(m),om,X)
    t=arb(rational(data['ordinary_scale']))
    assert arb('2.7e-22')<t<arb('2.8e-22')
    return h,g,arb(m),om,X,t,list(map(arb,y))

def reference():
    p,q,d,c,e,m,om,data=inputs()
    ctx.dps=19000
    h=geometry(p,q,d,c,e)
    b=sum(k*arb(j) for k,j in zip(calibration(h,arb(m)),om))
    assert arb('-1.01e-16000')<b<arb('-.99e-16000')
    print("Normalized reference",b.str(12),flush=True)

def clipped():
    reference()
    h,g,m,om,X,t,Y=get()
    lowcheck.check(g)
    low_slope.check(g)
    late_slope.check(g)
    # Start from the last lowcheck probe j=3, with negative upper sign.
    vv=list(map(arb,['.0021','.0018','.0015','.00125','.0005']))
    vv.extend(t*arb(x) for x in ['4','1.9','1','.6','.3','.1','.02'])
    assert all(u>v for u,v in zip(vv,vv[1:]))
    ft=g['Q'](X).log()+g['K'](X).log()/m
    assert ft-vv[0]**2 > g['A'].log()+(g['h0'].log()+3)/m
    c=periods.jets(h,m,X,om)
    assert len(c)==12
    chords.circle(g)
    R=arb(chords.RADIUS)
    for i,v in enumerate(vv):
        assert v**2>arb('1e-50')
        z=chords.chord(g,v)
        assert (-1)**i*z>arb('1e-420')
        if i>=5:
            w=sum(x*v**(2*j+3) for j,x in enumerate(c))
            w+=arb(0,(2*(v/R)**27).upper())
            assert w.overlaps(z) and (-1)**i*w>arb('1e-420')
        print('Chord',i, v.str(8), z.str(8),flush=True)
    chord_slope.verify(h,g,m,om,X,t,Y)
    print('59 exterior brackets. 2 x 22 central, 2 x 3 double, 8 + 1 peak.',flush=True)

def full():
    h,g,m,om,X,t,Y=get()
    chords.circle(g)
    c=periods.jets(h,m,X,om)
    assert len(c)==12
    nu=1/m
    ft=g['Q'](X).log()+nu*g['K'](X).log()
    periods.domain(h,om,nu,ft)
    print('Sampling the eight regular columns (10240 nodes).',flush=True)
    rows=periods.columns(h,om,nu,ft,n=10240,depth=12)
    assert len(rows)==12 and all(len(row)==8 for row in rows)
    D=[sum(x*y for x,y in zip(row,Y+[arb(1)]))for row in rows]
    print('Maximum column radius',max(x.rad() for row in rows for x in row).str(8),flush=True)
    full_slope.verify(t,c,D)

def plane():
    import plane as pl
    pl.check()

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    for name,digest in [
        ('coefficients.json','03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c'),
        ('monomials.txt','f0f9bb058d390320b90e3d839a3e362e6cea854f733badf741e0c7a051e6c48d')]:
        raw = (Path(__file__).resolve().parent/name).read_bytes().replace(b'\r\n',b'\n')
        if name.endswith('.json'):
            raw = raw.replace(b'\n',b'\r\n')
        assert hashlib.sha256(raw).hexdigest()==digest, 'Data mismatch: '+name
    jobs={'--plane':plane, '--outer':clipped, '--inner':full}
    todo=sys.argv[1:] or list(jobs)
    for key in todo:
        jobs[key]()
    if set(todo)==set(jobs):
        print('All arithmetic checks passed for the fixed field (75 hyperbolic brackets).')

if __name__=='__main__':
    main()
