"""Experimental polynomial residuals for the five central turn windows.

The interval checks use python-flint. They are independent of Arb quadrature
for arc *validation*, but use the published verifier to choose the probes
and compare the results. Run with python -I -B residuals.py.
"""
from pathlib import Path
from argparse import ArgumentParser
import sys
import json

from flint import arb, arb_poly as P, arb_series as S, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Paper75' / 'arxiv' / 'anc'))
from check import get
from late_slope import CENTRAL, geometry, integral, _root


def rad10(n):
    return arb(10)**(-n)


def abssum(poly):
    return sum(map(abs, poly.coeffs()), arb(0)).upper()


def dyadic(x, bits=800):
    """Round a proposal to a prescribed dyadic grid."""
    s = arb(2)**bits
    y = (x.mid()*s+arb(1)/2).floor()/s
    assert y.is_exact()
    return y


def num(x):
    return int((x*2**1200).fmpz())


def coeff(x):
    return [num(y) for y in x.coeffs()]


def primitive(x):
    return [0]+[num(y)//(i+1) for i,y in enumerate(x.coeffs())]


def sample(poly, tol):
    bits = -int(float(tol.log()/arb(2).log()))+48
    return P([dyadic(x,bits) for x in poly.coeffs()])


def eval_quad(coefs, z):
    return (coefs[2]*z+coefs[1])*z+coefs[0]


def wall_diff(g, a, b):
    """H(b)-H(a), eliminating the pole at xm via the common height."""
    Qa, Qb = g["Q"](a), g["Q"](b)
    rr = g["RR"]
    assert rr[2][0] > b and a > rr[3][0]
    v = g["wconst"]*(b-a) + g["m"]*g["G"]*(1/Qb-1/Qa)
    for x, c, d in rr[:2]:
        v += d*((b-x)/(a-x)).log() - c*(1/(b-x)-1/(a-x))
    v += (rr[2][2]-rr[3][2])*((b-g["xp"])/(a-g["xp"])).log()
    v += rr[3][2]*g["m"]*(Qa/Qb).log()
    assert v.overlaps(g["H"](b)-g["H"](a))
    return v


def peval(poly, x):
    p = 0
    for coef in reversed(poly.coeffs()):
        p = x*p+coef
    return p


def wall_model(g,tau,a,b,tol):
    """Subtract a multiple of the height derivative before integrating.

    This removes the pole without logarithms or power series in K on
    the wall. Only the polynomial identity is used to certify the value.
    """
    m, G, Q, K, numer = (g[k] for k in ("m","G","Q","K","num"))
    d = dyadic(g['RR'][3][2])
    N = m*numer-m*m*G*Q.derivative()*K-d*m*(K.derivative()*Q*Q+m*Q.derivative()*Q*K)
    D = m*Q*Q*K
    ctx.cap=300
    mid,dx = (b+a)/2, (b-a)/2
    s = S([mid,dx])
    fh = sample(peval(N,s)/peval(D,s),tol)
    s = P([mid,dx])
    assert abssum(fh*D(s)-N(s)) < tol
    F = fh.integral()
    wall = tau*dx*(F(1)-F(-1))+arb(0,tol)
    assert abs(d) <= 10
    return wall, fh.length(), num(d), primitive(fh)


def panel(g, r, tau, l, h, symmetric, cap, tol, jtol):
    """Propose by a local expansion, test by polynomial identities only."""
    m, p, q, D = (g[k] for k in ("m","p","q","delta"))
    x0, dx = (h+l)/2, (h-l)/2
    ctx.cap = cap
    s = S([x0,dx])
    s2 = s*s
    z = r*(1-s2)
    J = ((1-s2).log()*m).exp()
    k = tau/J
    v = ((q*r+(k-tau)/s2)/D).sqrt()
    w = ((1-p+p*z-k)/D).sqrt()
    u0 = eval_quad(g["E2"],z)*s2*v
    u1 = (2*u0 if symmetric else u0+eval_quad(g["E1"],z)*s*w)
    f = 2*dx*r*J*u1/(z*z)
    J = sample(J,jtol)
    v,w,f = (sample(y,tol) for y in (v,w,f))
    if not (2*v[0]-abssum(v) > 0 and abssum(v) < 10 and
            2*w[0]-abssum(w) > 0 and abssum(w) < 1):
        return None
    s = P([x0,dx])
    s2 = s*s
    z = r*(1-s2)
    jres = (1-s2)*J.derivative()+2*m*dx*s*J
    ures = J*(D*s2*v*v-q*r*s2+tau)-tau
    wres = J*(D*w*w-1+p-p*z)+tau
    u0 = g["E2"](z)*s2*v
    u1 = (2*u0 if symmetric else u0+g["E1"](z)*s*w)
    fres = z*z*f-2*dx*r*J*u1
    if not (abssum(jres)<jtol and abssum(ures)<tol and
            abssum(wres)<tol and abssum(fres)<tol):
        return None
    F = f.integral()
    nj,nv,nw,nf = [a.length() for a in (J,v,w,f)]
    # Rough schoolbook multiplication budget for the four residuals.
    cost = nv**2+nw**2+nj*(2*nv+2*nw+max(nv,nw))+18*(nj+nv+nw+nf)
    wit = dict(h=num(h),j=coeff(J),v=coeff(v),w=coeff(w),f=primitive(f))
    return J(-1),J(1),F(1)-F(-1),nj+nv+nw+nf,cost,wit


def panels(g, r, tau, l, h, symmetric, cap, tol, jtol, depth=0):
    assert depth < 14
    result = panel(g,r,tau,l,h,symmetric,cap,tol,jtol)
    if result:
        yield result
    else:
        middle = (l+h)/2
        yield from panels(g,r,tau,l,middle,symmetric,cap,tol,jtol,depth+1)
        yield from panels(g,r,tau,middle,h,symmetric,cap,tol,jtol,depth+1)


def test(g, r, cap, digits):
    m,q,p,Q,K = (g[k] for k in ("m","q","p","Q","K"))
    tau = 1-q*(1-r)
    residual = lambda x: (Q(x)/r)**m*K(x)-tau
    a0 = _root(residual,g['xm'],g['X'])
    b0 = _root(residual,g['X'],g['xp'])
    a, b = map(dyadic,(a0,b0))
    sa, sb = (dyadic((1-Q(y)/r).sqrt()) for y in (a,b))
    assert arb('-.117') < a < arb('-.105') and arb('.121') < b < arb('.321')
    assert arb('.002') < sa < sb < arb('.32')
    assert arb('.92') < r < arb('.93') and arb('2e-33') < tau < arb('.03')
    assert g['U'](a) < 0 < g['U'](b) and g['W'](a) < g['W'](b) < -arb('.12')
    assert tau/2 < K(a) and arb('.4') < K(b) < arb('.655') and g['delta'] > 10
    assert abssum(g['E1']) < 10000 and abssum(g['E2']) < 10000
    assert abs(g['B'](a)) < 10 and abs(g['B'](b)) < 10
    tol = rad10(digits)
    jtol = tol*tau*rad10(5)
    count, terms, head, value, cost = 0,0,arb(1),arb(0),0
    arcs = [[],[]]
    for l,h,symmetric in [(arb(0),sa,True),(sa,sb,False)]:
        for left,right,part,size,muls,data in panels(g,r,tau,l,h,symmetric,cap,tol,jtol):
            assert abs(head-left) < 2*jtol
            head = right
            value += part
            terms += size
            cost += muls
            arcs[0 if symmetric else 1].append(data)
            count += 1
        if symmetric:
            Ja = head
    assert count < 1000
    Jb = head
    for x,s,Js in ((a,sa,Ja),(b,sb,Jb)):
        assert abs(Q(x)-r*(1-s*s)) <= tol
        assert abs(K(x)*Js-tau) <= tol*tau/4
    wall, wall_size, d, pw = wall_model(g,tau,a,b,tol)
    assert (wall+arb(0,tol*10**9)).overlaps(tau*wall_diff(g,a0,b0))
    boundary = wall+Ja*g['B'](a)-Jb*g['B'](b)
    # Uniform bound from the ODE, the two radical residuals and the
    # density residual. See LATE.txt.
    N = boundary+value+arb(0,tol*10**12)
    rel = tau*(r/g['A'])**m
    ref = -tau*integral(g,1,(rel,0,r,a0,b0),tol='1e-155')
    assert N.overlaps(ref) and not N.contains(0)
    witness = dict(r=num(r),a=num(a),b=num(b),sa=num(sa),sb=num(sb),
        c=d,wall=pw,arcs=arcs,digits=digits)
    return tau, N, count, terms, cost,wall_size,sa,sb,witness


def refine(g,j):
    """Find the center to high precision using the ancillary quadratures."""
    j = arb(j)
    for _ in range(3):
        pars = geometry(g,1,j)
        v = integral(g,1,pars,tol='1e-150')
        s = integral(g,1,pars,derivative=True,tol='1e-90')
        j = (j-v/(s-v)).mid()
    return j


def run(index,cap):
    _,g,m,_,X,*_ = get()
    ctx.dps = 310
    T = g["Q"](X).log()+g["K"](X).log()/m
    j = refine(g,CENTRAL[5-index])
    pars = geometry(g,1,j)
    _,_,r,a,b = pars
    tau = 1-g['q']*(1-r)
    H = T-r.log()-tau.log()/m
    slope = integral(g,1,pars,derivative=True,tol='1e-40')
    width,digits = [(40,75),(40,75),(40,75),(47,89),(65,125)][index-1]
    fmt = lambda x: '%.8g'%float(x)
    print(f'Window {index}: cap={cap}, residual < 1e-{digits}, log-tau radius ~1e-{width}',flush=True)
    print('deficit, r, tau, a, b, K(a), paper slope:',
          *map(fmt,(H,r,tau,a,b,g["K"](a),slope)),flush=True)
    d = tau*rad10(width)/g['q']
    probes = [dyadic(r-d),dyadic(r+d)]
    tests = [test(g,x,cap,digits) for x in probes]
    for x,(t,y,n,terms,cost,wall_size,sa,sb,_) in zip(probes,tests):
        print('r*2^800 =',int((x*2**800).fmpz()))
        print('s endpoints',fmt(-sa),fmt(sb),'N',y.str(6),'panels',n,
              'coefficients',terms,'muls',cost,'wall coefficients',wall_size,flush=True)
    lo,hi=tests
    assert lo[1]*hi[1]<0
    delta=(hi[0]/lo[0]).log()
    secant=(hi[1]-lo[1])/delta
    deriv=secant+arb(0,10**20*delta)
    # Conditional on the analytic bounds in the note.
    assert not deriv.contains(0)
    assert abs(deriv) > max(abs(lo[1]),abs(hi[1]))
    print('secant in log-tau',secant.str(8),'slope budget',fmt(delta*10**20),flush=True)
    return [row[-1] for row in tests]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser = ArgumentParser()
    parser.add_argument('index',type=int,nargs='*',choices=range(1,6))
    parser.add_argument('--cap',type=int,default=112)
    parser.add_argument('--emit',action='store_true',help='write lateN.json files for the Lean data generators')
    args=parser.parse_args()
    for index in args.index or range(1,6):
        rows = run(index,args.cap)
        if args.emit:
            path = Path(__file__).resolve().parent / ('late%d.json'%index)
            path.write_text(json.dumps(rows,separators=(',',':')))
