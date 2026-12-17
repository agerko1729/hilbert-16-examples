"""Central derivative inclinations on the intermediate contours."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from disks import check, find_radius
from prime import derivative
from flint import arb,acb,arb_poly,ctx

switches = [
    ('-2299.9409','0.3'),('-1532.4596','0.2'),('-261.1883','2e-7'),
    ('-71.8109','1e-9'),('-27.9756','7e-11'),('-12.4886','1e-11'),
    ('-5.67565','3e-12'),('-2.0050','4e-13'),('3.1375','1e-17'),
    ('7.9895','3e-22')]

def segments(lo,hi):
    sign=1
    T=arb('1e-90')
    for c,S in switches:
        u,S=arb(c),arb(S)
        x,y,a,b=[u+arb(j)for j in ('-.1','-.05','-.004','.004')]
        yield lo,x,sign,T
        yield x,y,sign,S
        yield y,a,sign,T
        yield a,b,0,S
        lo,sign=b,-sign
    yield lo, hi, sign,T

def interpolate(g,l,h,N,tol):
    vals=[]
    f0=g['A'].log()+g['h0'].log()/g['m']
    for i in range(N+1):
        z=l+h*(1+(arb.pi()*i/N).cos())/2
        a=derivative(g,f0+z/g['m'],tol)
        vals.append(acb(a))
    dd=acb.dft(vals+list(reversed(vals[1:-1])))
    coeff=[dd[k].real/N for k in range(N+1)]
    coeff[0]/=2
    coeff[-1]/=2
    err=(sum(a.rad() for a in coeff)+arb('1e-100')+
         arb('1e16')*arb(4)**(-N))
    # Omit high coefficients only at the cost of their full size.
    while len(coeff)>1 and abs(coeff[-1])<err/1000:
        err+=abs(coeff.pop())
    x=arb_poly([0,1])
    a,b=arb_poly([1]),x
    val=coeff[0].mid()*a
    for c in coeff[1:]:
        val+=c.mid()*b
        a,b=b,2*x*b-a
    return val,err

def cover(A,err,l,r,sign,T,k):
    x,h=(l+r)/2,(r-l)/2
    B=A(arb_poly([x,h]))
    t=sum(abs(v)for v in B.coeffs()[1:])+err
    if (sign and sign*B[0]-t>T) or (not sign and abs(B[0])+t<T):
        return
    if k>22: raise ValueError((l,r,sign,T,err,B[0],t))
    cover(A,err,l,x,sign,T,k+1)
    cover(A,err,x,r,sign,T,k+1)

def block(g,l,h,parts):
    r=l+h
    if r< -600:
        N,tol=43,'1e-15'
    elif r< -25:
        N,tol=58,'1e-22'
    elif r<7:
        N,tol=72,'1e-28'
    elif r<13:
        N,tol=93,'1e-43'
    else:
        N,tol=155,'1e-85'
    A,err=interpolate(g,l,h,N,tol)
    assert err.is_finite()
    for u,v,s,T in parts:
        if l>v or r<u: continue
        # Intersect, using outward bounds also at equal endpoints.
        a=max(arb(-1),(2*(u-l)/h-1).lower())
        b=min(arb(1),(2*(v-l)/h-1).upper())
        assert a<=b
        try: cover(A,err,a,b,s,T,0)
        except ValueError as e:
            print('failure at',l.str(12),h.str(12),flush=True)
            raise
    return N+1

def data():
    if not __debug__:raise RuntimeError('Assertions required')
    _,g,m,_,_,_,_=check.get()
    ctx.dps=160
    j0=m*(arb('.026')/g['A']).log()-g['h0'].log()
    end=g['mxpos'].log()-m*arb('.0021')**2
    assert j0>-2700 and end<14 and g['xr']>arb('.96')
    return g,j0,end

def main(mode):
    g,j0,end=data()
    parts=list(segments(j0,end))
    if mode=='--smoke':
        starts=[arb(j)for j in ('-2300','-1532.5','-312','-6','7.7','13.506')]
    else: starts=[j0]
    count=nodes=0
    while starts:
        left=starts.pop(0)
        rad=find_radius(g,left)
        step=rad*arb('.6')
        last=left+step>end
        if last: step=end-left
        if mode!='--smoke' and not last: starts.append(left+step)
        if mode!='--disks': nodes+=block(g,left,step,parts)
        count+=1
        if mode=='--smoke' or count%20==0:
            print(count,left.str(9),step.str(7),flush=True)
    print('blocks',count,'nodes',nodes,mode or 'full',flush=True)

if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '')
