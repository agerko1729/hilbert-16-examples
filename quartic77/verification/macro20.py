"""Check the 33 exterior simple zeros at the contact and two asymptotic signs."""
import form20, contours20, disks20 as d
from flint import arb, acb, ctx
from pathlib import Path
import json
def outer(gg,m,om,detail=False):
    L,A,V,d,c,e,p,q,xp,xm=gg
    def angle(x):
        return arb.atan2(e*x-c*d,c*x+e*d)
    a=angle(V.sqrt())
    b=angle(-V.sqrt())+2*arb.pi()
    a1,a2,G=om[0],om[3],om[6]
    def term(t,anal):
        W,U=t.sin_cos()
        lam=p-1+(q-p)*W**2
        return (a1*U+a2*W+2*G*(q-p)*U*W)*lam.pow(1/m-1,analytic=anal)
    mean=acb.integral(term,a,b,abs_tol=arb("1e-28"),rel_tol=arb("1e-28"))
    def edge(x):
        T=om[7]+om[8]*x+om[9]*x**3+om[10]*x**5
        W=e*x-c*d
        return T*(p-1+(q-p)*W**2)**(1/m-1)
    ja,jb=edge(V.sqrt()),edge(-V.sqrt())
    assert mean.is_finite() and mean.imag.contains(0)
    return mean.real+ja-jb


def model():
    ctx.prec=790
    row=json.loads((Path(__file__).resolve().parent/"center.json").read_text())
    approx=lambda n:[arb(y)+arb(0,"1e-110") for y in row[n]]
    C,D,X,m,a=approx('v')
    B=arb("57.1693")+arb(0,"1e-110")
    ge=form20.geometry(C,a,B,B+D)
    om=approx('a')
    om[2]=arb(1)
    g=contours20.model(ge,m,om,X)
    g['tail']=outer(ge,m,om)
    return g

# Order on their own families is increasing in t or j.
mid=[
    (1, -1, "0.0166493711700218819"),
    (1, 1, "0.04784237233832305230"),
    (1, -1, "0.472342580518199585"),
    (1, 1, "0.789350311371866614"),
    (-1, 1, "0.0490285314997135886"),
    (-1, -1, "0.470633805431320507"),
    (-1, 1, "0.787712289580709887"),
]
high=[
    (1, 0, -1, "-123.94201228412842898753"),
    (1, 0, 1, "-49.060218430034714106296"),
    (1, 0, -1, "-19.427877691197056173863"),
    (1, 0, 1, "-6.5452400312469317348110"),
    (1, 0, -1, "-0.21152950436199852393398"),
    (-1, 0, -1, "-127.40867104506514250044"),
    (-1, 0, 1, "-51.151812923315336188023"),
    (-1, 0, -1, "-20.540343655228704664921"),
    (-1, 0, 1, "-6.9552584511202166917645"),
    (-1, 0, -1, "-1.9650172233390883733622"),
    (-1, 1, -1, "-1.8966051652261107688113"),
]
def check_middle(g,brackets=mid):
    m,A=g["m"],g["A"]
    assert (arb(".8")/g["Ym"])**m < arb("1e-65")
    assert g["Ym"]<A-arb('1e-61')
    assert m*arb('1e-65')/g["Ym"]<arb("1e-61")
    assert arb("4e4")*arb("1e-61")/g["Ym"]**2<arb("1e-50")
    a=arb('.005')
    assert arb("1e5")*(a/arb(".016"))**(m/2)/(a*(m/2-1))<arb('1e-140')
    for i,tests in ((1,4),(-1,3)):
        last=max(g['saddle'],arb(".016"))
        groups=[(s,v)for a,s,v in brackets if a==i]
        assert len(groups)==tests
        for s,v in groups:
            lo,hi=arb(v)-arb("1e-14"),arb(v)+arb("1e-14")
            assert last<lo<hi<arb(".8")
            last=hi
            vals=[g["middle"](p,i)for p in (lo,hi)]
            assert -s*vals[0]>arb("1e-19") and s*vals[1]>arb("1e-19"), vals
            slope=d.disk_slope(g,i,lo,hi)
            print('Middle',i,v,"I'(h)",slope.str(9,more=True),flush=True)
            assert i*s*slope>arb('1e-8')

def check_high(g,brackets=high):
    j0=g['m']*(arb(".8")/g["A"]).log()-g['h0'].log()
    assert j0 < -140 and g['saddle']<g['cutplus']<arb('.8')
    assert g['cutneg'].log()>arb('-1.85') and g['mxpos'].log()>49
    for i,full,n in [(1,0,5),(-1,0,5),(-1,1,1)]:
        groups=[(s,v)for a,b,s,v in brackets if a==i and b==full]
        assert len(groups)==n
        last=j0
        for s,v in groups:
            l,r=arb(v)-arb("1e-18"),arb(v)+arb("1e-18")
            assert last < l < r < (0 if i>0 else arb("-1.85"))
            last=r
            boxes=[d.geometry(g,i,t)for t in (l,r)]
            vals=[d.integral(g,i,p,full,tol="1e-115") for p in boxes]
            assert -s*vals[0]>arb("1e-31") and s*vals[1]>arb("1e-31"), vals
            p=[a.union(b)for a,b in zip(*boxes)]
            slope=d.integral(g,i,p,full,True,tol="1e-29")
            print('High',i,full,v,"I'(h)",slope.str(8,more=True),flush=True)
            assert i*s*slope>arb("1e-12")
def check():
    if not __debug__:raise RuntimeError('Assertions required')
    import low20
    g=model()
    low20.check(g)
    with ctx.workprec(300):
        check_middle(g)
    with ctx.workprec(520):
        check_high(g)
    print('33 simple finite brackets passed. Both signs for the low pairs passed.')
if __name__=='__main__':check()
