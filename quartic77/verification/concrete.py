"""The second field, with m=2789, uses the input integers and no Newton steps."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import form20 as fc, integral20 as it, params, clip
import contours20, macro20, finite, low20
from flint import arb,arb_series,ctx,arb_mat

mid=[
    (1, -1, '0.0166533937700088784101711'),
    (1, 1, '0.0478481288880666348699117'),
    (1, -1, '0.472346178549246348503725'),
    (1, 1, '0.789353151164751559827810'),
    (-1, 1, '0.0490344896128834537484944'),
    (-1, -1, '0.470637418176650712207010'),
    (-1, 1, '0.787715153298569196876734'),
]
high=[
    (1, 0, -1, '-123.942576885738244284268'),
    (1, 0, 1, '-49.0604201250053841476198'),
    (1, 0, -1, '-19.4279534370698447470274'),
    (1, 0, 1, '-6.54526427946534691216899'),
    (1, 0, -1, '-0.211542429571163267639721'),
    (-1, 0, -1, '-127.409239370211291647223'),
    (-1, 0, 1, '-51.1520161727767747876776'),
    (-1, 0, -1, '-20.5404200291816113130102'),
    (-1, 0, 1, '-6.95528149161748346181627'),
    (-1, 0, -1, '-1.96502039561256835891841'),
    (-1, 1, -1, '-1.89660782132035190488417'),
]
def other(data):
    ge,xi,om,y=data
    m=arb(2789)
    g=contours20.model(ge,m,om,xi)
    g["tail"]=macro20.outer(ge,m,om)
    low20.check(g,integer_m=True)
    with ctx.workprec(300): macro20.check_middle(g,mid)
    with ctx.workprec(520): macro20.check_high(g,high)
    finite.check(g,y)

def series(data):
    ge,xi,om,y=data
    m=arb(2789);v=[0,0,xi,m,0]
    n=19
    terms,tang,_,f=fc.rows(v,terms=n,geom=ge)
    assert tang.contains(0) and abs(tang)<arb('1e-400')
    it.domain(ge,v,f)
    W=fc.vec(arb_mat(terms)*fc.col(om))
    s=arb_series([0,1])
    # w = v sqrt((1-exp(-v^2))/v^2)
    b=1-(-s**2).exp()
    w=s*arb_series([b[k+2] for k in range(ctx.cap-2)]).sqrt()
    test=sum(-2*8**(2*i+1)*W[i]*w**(2*i+1) for i in range(1,n+1))
    C=[test[2*j+1] for j in range(n+1)]
    D=fc.vec(arb_mat(it.matrix(ge,om,m,f,n=1968,depth=16))*fc.col(y+[1]))
    Dstar,Cstar=D[10],C[11]
    print("Integer-exponent D10, c23", Dstar.str(12), Cstar.str(12),flush=True)
    assert 3060000<Dstar<3080000 and 7200000<Cstar<7300000
    assert abs(W[0])<arb("1e-340")
    # Evaluate the scaled *differences* of Taylor polynomials. Derivatives
    # are in the positive arguments x = u/lambda, v/lambda, v/sqrt(lambda).
    b=[arb(t.numerator)/t.denominator for t in clip.polynomial()]
    l=arb('1e-16');rt=arb('1e-8')
    d=[]
    for j in range(31):
        k=(j+1)//2
        coeff=(-1)**k*(2*k+1)*C[k]/4 if j%2 else D[k]
        d.append(coeff*l**(j-20)-(Dstar*b[j] if j<=20 else 0))
    e0=sum((j+1)*abs(t) for j,t in enumerate(d[:21]))
    e1=sum((j+1)*abs(t) for j,t in enumerate(d) if j>20)
    assert e0<arb('1e-14') and e1<arb('1e-7')
    print("Whole comparison bounds",e0.str(5,more=True),e1.str(5,more=True),flush=True)
    for a in (1,4):
        e=arb(0)
        for i in range(1,n+1):
            deg=2*i+1
            h=(4*(-1)**i*Dstar*b[2*i-1]/deg if i<=10 else 0)
            e+=abs(C[i]*l**(deg-22)-h)*(a+deg)*a**(deg-1)
        print("Inner cap comparison bound",a,e.str(5,more=True),flush=True)
        assert e < (arb('5e-7') if a==1 else 5*10**6)
    e=arb(0)
    for i in range(1,n+1):
        deg=2*i+1
        h=-40*Dstar/21 if i==10 else Cstar if i==11 else 0
        e+=abs(C[i]*rt**(deg-23)-h)*(deg+1)
    assert e<1
    print("Outer cap comparison bound",e.str(5,more=True),flush=True)
    # Both series have coefficient of degree k bounded by 1e24 * 200^k.
    # Sum geometric tails for argument |x|<=a, after scaling by s^b.
    for degree,a,s,b in [(31,1,l,20),(41,4,l,22),(41,1,rt,23)]:
        t=200*a*s
        assert t<arb('.01')
        assert 4*(degree+1)*arb('1e24')*t**degree/s**b<arb('1e-18')
    print("All scaled Taylor remainders with derivatives are below 1e-18.")

def check():
    if not __debug__: raise RuntimeError("Assertions required")
    import windows,catalogue
    windows.check()
    catalogue.check(integer=True)
    ctx.dps=490
    data=params.parameters()
    other(data)
    series(data)
    print("All integer-exponent interval bounds passed.")

if __name__=='__main__':check()
