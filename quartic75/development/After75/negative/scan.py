"""Sample intermediate tests for the exact 75-cycle field. No exclusion between samples."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from peaks import get, arb, ctx, integral
import low_slope
import late_slope
import chord_slope
import chords


def segment(a,b,n,last=True):
    a,b=arb(a),arb(b)
    for j in range(n+int(last)):
        yield a+(b-a)*j/n


def scan(s,fun,name):
    vals=[]
    count=0
    last=None
    for x in s:
        v=fun(x)
        assert v.is_finite() and not v.contains(0),(name,x.str(20),v.str(12))
        sg=1 if v>0 else -1
        if count and sg!=last:
            vals.append((float(w),float(x)))
        if not count:
            print(name,"initial",x.str(8),v.str(8),flush=True)
        w,last=x,sg
        count+=1
    print(name,"last",x.str(10),v.str(8),flush=True)
    print(count,"probes,",len(vals),"changes",flush=True)
    for l,r in vals:
        print("  [%.8g, %.8g]"%(l,r),flush=True)
    return len(vals)


def ranges(g,i,k):
    a=".026" if i==1 else ".112"
    mid = list(segment(a,".72",8*k))
    if i==1:
        # Contacts move rapidly close to the right-hand ellipse crossing.
        mid += list(segment(".11191",".11689",k))
        mid.sort()
    t = arb(".72")
    j0 = g["m"]*(t/g["A"]).log()-g["h0"].log()
    late = list(segment(j0,-16,6*k,False))
    if i<0:
        late += list(segment(-16,"-1.30",4*k,False))
        late += list(segment("-1.3",g["cutneg"].log()-arb("1e-15"),k))
    else:
        late += list(segment(-16,3,4*k))
    return mid,late


def slope(g,i,k):
    ctx.prec=390
    name = "Lower major" if i==-1 else "Lower central"
    mid,late=ranges(g,i,k)
    def dmiddle(t):
        # The original routine's 125 bisections can leave unresolved
        # contacts 1e-65 to 1e-38 from the right-hand ellipse crossing.
        old = low_slope.root
        try:
            low_slope.root=late_slope._root
            return low_slope.disk_slope(g,i,t,t)
        finally:
            low_slope.root=old
    def dlate(j):
        a=late_slope.geometry(g,i,j)
        return late_slope.integral(g,i,a,derivative=True,tol="1e-22")
    a=scan(mid,dmiddle,name+" I'(h), t")
    b=scan(late,dlate,name+" I'(h), j")
    return a+b


def central(g,k):
    ctx.prec=420
    j0 = g["mxpos"].log()-g["m"]*arb(".095")**2
    a=scan(segment(3,j0,k),lambda j:-g["late"](j,1)[0],"Upper central I/h, j")
    vals=list(segment(".095",".0025",3*k,False))+list(segment(".0025",".00045",k))
    def chord(v):
        a,b=chord_slope.endpoints(g,g["X"],v)
        wall,arc=chords._funcs(g,v,g["X"])
        return integral(wall,a,b,"1e-98")+integral(arc,g["Q"](b),g["Q"](a),"1e-98")
    b=scan(vals,chord,"Upper central I/h, v")
    return a+b


if __name__ == "__main__":
    g=get()
    k=int(sys.argv[1]) if len(sys.argv)>1 else 40
    counts = (slope(g,-1,k),slope(g,1,k),central(g,k))
    print("Sign changes in the lower major derivative, lower central derivative, "
          "and upper chord value",counts)
