"""Independent contour checks. Run python -I -B review.py."""
import hashlib
import json
from pathlib import Path

from flint import acb, arb as R, arb_series, ctx

if not __debug__:
    raise RuntimeError("Assertions are required.")
ctx.prec = 450
data = (Path(__file__).resolve().parents[3] /
        "Paper75/arxiv/anc/coefficients.json").read_bytes()
data = data.replace(b'\r\n', b'\n').replace(b'\n', b'\r\n')
assert hashlib.sha256(data).hexdigest() == (
    "03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c")
data = json.loads(data)
p, q, t, d, m = [R(data['geometry'][k]) for k in ('p','q','t','d','m')]
c, e = (1-t*t)/(1+t*t), 2*t/(1+t*t)
A, L0, D = 1-1/q, 1-1/p, q-p
a,b,f,l,n,g,G,T0,T1,T3,T5 = map(R, data['omega'])
center = R('-1.29522955479054395')

def root(fn, u, v):
    u, v = R(u).mid(), R(v).mid()
    s = 1 if fn(v) > 0 else -1
    assert s*fn(u) < 0 < s*fn(v)
    for _ in range(400):
        mid = ((u+v)/2).mid()
        h = s*fn(mid)
        if h > 0:
            v = mid
        elif h < 0:
            u = mid
        else:
            break
    return u.union(v)

def intg(fn, u, v, tol):
    ans = acb.integral(fn, u, v, abs_tol=R(tol), rel_tol=R(tol))
    assert ans.is_finite() and ans.imag.contains(0)
    return ans.real

def A1(z):
    return a + z*(b+f*z)

def A2(z):
    return l + z*(n+g*z)

def minuspsi(u,w,du,dw):
    x = c*u+e*w
    z = 1-u*u-w*w
    k = p*u*u+q*w*w-1
    dz = -2*(u*du+w*dw)
    dk = 2*(p*u*du+q*w*dw)
    om = A1(z)*dw-A2(z)*du-z*(f*w-g*u)*dz/2+G*dk
    T = T0+x*(T1+x*x*(T3+T5*x*x))
    return (om-T*(dz/z+dk/(m*k)))/(z*k)

def full(j):
    # Integrate the difference between the two U branches of omega/(Q k).
    # The positive U branch traverses increasing Q on the lower oval.
    r = (q*A/m)*j.exp()
    fun = lambda z: q*(A-z)-r*(A/z)**m
    h = m*A/(m+1)
    z0,z1 = root(fun,'0.915',h),root(fun,h,A)
    eps = R('1e-74')
    left,right = (z0+eps).mid(),(z1-eps).mid()
    assert z0<left<right<z1
    tail = R(0)
    for s,z,end in [(1,left,z0),(-1,right,z1)]:
        Y = z.union(end)
        k = r*(A/Y)**m
        assert s*(m*k/Y-q)>0
        # Monotonicity bounds the integral of |du| by the endpoint value.
        height = (fun(z)/D).sqrt()
        tail += (2*abs(A2(Y))*height+abs(Y*g)*height*abs(z-end))/(Y*k)
    assert tail < R('1e-31')
    def fn(z,analytic):
        k = r*(A/z).pow(m,analytic=analytic)
        u = ((q*(A-z)-k)/D).sqrt(analytic=analytic)
        du = (m*k/z-q)/(2*D*u)
        return (-2*A2(z)*du+z*g*u)/(z*k)
    return intg(fn,left,right,'1e-33')+R(0,tail.abs_upper())

def slope():
    r = (q*A/m)*(center+R(0,'1e-17')).exp()
    fun = lambda z: q*(A-z)-r*(A/z)**m
    E = lambda z: (m-1)*A2(z)+z*(n+R('2.5')*g*z)
    h = m*A/(m+1)
    z0, z1 = root(fun,'0.915',h),root(fun,h,A)
    eps = R('1e-12')
    left,right = (z0+eps).mid(),(z1-eps).mid()
    assert z0<left<right<z1
    tail = R(0)
    for z,end in [(left,z0),(right,z1)]:
        Y = z.union(end)
        # The concave radicand lies above the chord from its zero to z.
        tail += 2*abs(E(Y))*abs(z-end)/(Y*Y*(D*fun(z)).sqrt())
    def fn(z,analytic):
        k = r*(A/z).pow(m,analytic=analytic)
        return E(z)/(z*z*(D*(q*(A-z)-k)).sqrt(analytic=analytic))
    ans = intg(fn,left,right,'1e-15')+R(0,tail.abs_upper())
    print("Full lower I'(h) throughout original full box",ans.str(9,more=True))
    assert R('6e-8')<ans<R('7e-8')

def wall(x):
    u,w = c*x+e*d, e*x-c*d
    return u,w,1-u*u-w*w,p*u*u+q*w*w-1

def minor():
    # Interval value on the original full box. The left minor wall runs
    # from outer to inner and the arc runs from inner to outer.
    r = (q*A/m)*(center+R(0,'1e-17')).exp()
    def fn(x):
        _,_,z,k = wall(x)
        return (z/A)**m*k-r
    xa,xb = root(fn,'-.123','-.122'),root(fn,'-.1218','-.121')
    za,zb = wall(xa)[2],wall(xb)[2]
    def arc(z,analytic):
        k = r*(A/z).pow(m,analytic=analytic)
        u = -((q*(A-z)-k)/D).sqrt(analytic=analytic)
        w = -((p*(z-L0)+k)/D).sqrt(analytic=analytic)
        du = (m*k/z-q)/(2*D*u)
        dw = (p-m*k/z)/(2*D*w)
        return (A1(z)*dw-A2(z)*du-z*(f*w-g*u)/2-G*m*k/z)/(z*k)
    def edge(x,analytic):
        u,w,_,_ = wall(x)
        return minuspsi(u,w,c,e)
    def between(F,u,v):
        return (v-u)*intg(lambda s,t: F(u+s*(v-u),t),0,1,'1e-14')
    value = between(edge,xa,xb)-between(arc,za,zb)
    assert value > R('5.1e-11')
    print("Left minor throughout original full box", value.str(9,more=True))

def curls():
    def wallcrit(x):
        u,w,z,k = wall(x)
        return (p*c*u+q*e*w)*z - m*x*k
    l = root(wallcrit,'-.122','-.121')
    r = root(wallcrit,'.9042','.905')
    peak = (1-m*A/(m+1)).sqrt()
    for label,(u,w),s in [('left contact',wall(l)[:2],-1),
                           ('right contact',wall(r)[:2],-1),
                           ('positive peak',(R(0),peak),-1),
                           ('negative peak',(R(0),-peak),1)]:
        u += R(0,'4e-15')
        w += R(0,'4e-15')
        U = arb_series([u,1],prec=2)
        W = arb_series([w,1],prec=2)
        curl = minuspsi(u,W,1,0)[1] - minuspsi(U,w,0,1)[1]
        assert s*curl > R('1e-5')
        print(label,curl.str(7,more=True))

if __name__ == '__main__':
    curls()
    minor()
    slope()
    for sign in [1,-1]:
        ans = full(center-sign*R('9e-18'))
        print("Full lower at smaller endpoint",ans.str(10,more=True))
        assert R('1e-25')<sign*ans<R('1e-23')
