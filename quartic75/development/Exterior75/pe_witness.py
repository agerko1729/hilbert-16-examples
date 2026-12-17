"""Dyadic witness proposals for the two lower peak chords far from tangency.

The arithmetic checks here use python-flint. Each panel ranges over [-1,1].
Polynomial coefficients in the witness are multiples of 2**-1200.
Run from Exterior75 with python -I -B pe_witness.py [--emit | --check].
"""
from pathlib import Path
import argparse
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Late75'))
from residuals import (P, S, arb, ctx, rad10, abssum, dyadic, num, coeff,
                       sample, eval_quad, peval, get, _root)


def read_num(n):
    x = arb(n)*arb(2)**-1200
    assert x.is_exact() and num(x)==n
    return x


class Arc:
    def __init__(self, g, kind, lo, hi):
        self.g, self.kind, self.lo, self.hi = g, kind, lo, hi
        self.start = {'low':g['q']*(1-lo)-1, 'base':arb(1), 'jump':arb(1),
                      'patch':g.get('kz'), 'ratio':arb(1)}.get(kind)

    def z(self, s):
        if self.kind == 'low':
            return self.lo+(self.hi-self.lo)*s*s
        if self.kind == 'top':
            g, u = self.g, self.hi*s
            return g['A']-(g['delta']/g['q'])*u*u
        return self.lo+(self.hi-self.lo)*s

    def propose(self, mid, dx):
        g, k = self.g, self.kind
        m,p,q,D = (g[n] for n in ('m','p','q','delta'))
        s = S([mid,dx])
        z = self.z(s)
        ht = dx*(self.hi-self.lo)
        if k == 'wall':
            return dict(f=ht*peval(g['Nreg'],z)/peval(g['Dreg'],z))
        h2 = eval_quad(g['E2'],z)
        if k == 'top':
            return dict(f=-2*ht*h2/(q*z*z))
        if k in ('jump','base','ratio'):
            j = ((z/self.lo).log()*m).exp()
            if k == 'ratio':
                return dict(j=j)
        elif k == 'patch' and self.start*(self.lo/self.z(mid-dx))**m < g['jtol']/100:
            j = S([])
        else:
            j = self.start*((self.lo/z).log()*m).exp()
        er,br = q*(1-z)-1, 1-p+p*z
        if k == 'low':
            v = ((er-j)/(s*s*D)).sqrt()
            return dict(j=j,v=v,f=4*ht*s*s*v*h2/(j*z*z))
        e,b = (er/D).sqrt(),(br/D).sqrt()
        h1 = eval_quad(g['E1'],z)
        if k in ('jump','base'):
            sign = -1 if k == 'jump' else 1
            return dict(j=j,e=e,b=b,f=-ht*j*(h2*e+sign*h1*b)/(z*z))
        u,w = ((er-j)/D).sqrt(),((br+j)/D).sqrt()
        return dict(j=j,e=e,b=b,u=u,w=w,
                    f=ht*h2/(D*z*z*(e+u)),g=ht*h1/(D*z*z*(b+w)))

    def fits(self, mid, dx, c):
        g, k = self.g, self.kind
        m,p,q,D = (g[n] for n in ('m','p','q','delta'))
        s = P([mid,dx])
        z = self.z(s)
        ht = dx*(self.hi-self.lo)
        tol = g['tol']
        if 'f' in c:
            f = c['f'].derivative()
            if not abssum(f) < 10**6:
                return False
        if k == 'wall':
            return abssum(g['Dreg'](z)*f - ht*g['Nreg'](z)) < tol
        h2 = g['E2'](z)
        if k == 'top':
            return abssum(q*z*z*f + 2*ht*h2) < tol
        sign = -1 if k in ('jump','base','ratio') else 1
        j = c['j']
        if not (abssum(z*j.derivative()+sign*m*z.derivative()*j) < g['jtol']
                and abssum(j) < 100):
            return False
        if k == 'ratio':
            return True
        for name in ('v','e','b','u','w'):
            if name in c:
                poly = c[name]
                norm = abssum(poly)
                if not (2*poly[0]-norm > arb('.001') and norm < 10):
                    return False
        er,br = q*(1-z)-1, 1-p+p*z
        if k == 'low':
            v = c['v']
            return (abssum(D*s*s*v*v-er+j) < tol and
                    abssum(z*z*j*f-4*ht*s*s*v*h2) < tol)
        e,b = c['e'], c['b']
        if not (abssum(D*e*e-er)<tol and abssum(D*b*b-br)<tol):
            return False
        h1 = g['E1'](z)
        if k in ('jump','base'):
            sign = -1 if k == 'jump' else 1
            return abssum(z*z*f + ht*j*(h2*e+sign*h1*b)) < tol
        u,w = c['u'], c['w']
        f2 = c['g'].derivative()
        return (abssum(f2) < 10**6 and abssum(D*u*u-er+j)<tol and
                abssum(D*w*w-br-j)<tol and
                abssum(D*z*z*(e+u)*f-ht*h2)<tol and
                abssum(D*z*z*(b+w)*f2-ht*h1)<tol)

    def panels(self, lo, hi, depth=0):
        assert depth < 20, (self.kind, lo, hi)
        mid, dx = (hi+lo)/2, (hi-lo)/2
        raw = self.propose(mid,dx)
        tol = self.g['tol']
        c = {n:sample(v.integral() if n in ('f','g') else v,
                      self.g['jtol'] if n=='j' else tol) for n,v in raw.items()}
        if self.fits(mid, dx, c):
            yield hi, c
        else:
            yield from self.panels(lo,mid,depth+1)
            yield from self.panels(mid,hi,depth+1)

    def load(self, data):
        lo = arb(0)
        for row in data:
            h = read_num(row['h'])
            assert lo<h<=1
            c = {n:P(list(map(read_num,xs))) for n,xs in row.items() if n!='h'}
            assert self.fits((lo+h)/2,(h-lo)/2,c), (self.kind,lo,h)
            yield h, c
            lo = h

    def run(self, witness):
        data, head = [], self.start
        moments = dict(f=arb(0), g=arb(0))
        reading = self.g.get('check')
        if reading:
            stream = self.load(witness[self.kind])
        else:
            stream = self.panels(arb(0),arb(1))
        for h, c in stream:
            if 'j' in c:
                assert abs(c['j'](-1)-head) < self.g['jtol']
                head = c['j'](1)
            for n in moments:
                if n in c:
                    moments[n] += c[n](1)-c[n](-1)
            row = {n:coeff(v) for n,v in c.items()} if witness is not None else {}
            row['h'] = num(h)
            data.append(row)
        assert data[-1]['h'] == 2**1200 and len(data)<500
        if witness is not None:
            witness[self.kind] = data
        if self.kind == 'ratio':
            assert head >= rad10(10)
            return 1/head
        if self.kind == 'low':
            assert abs(head-self.g['kz']) < self.g['jtol']
        if self.kind == 'patch':
            return moments['g']-moments['f']
        return moments['f']


def regular(g):
    m, G, Q, K, numer = (g[n] for n in ('m','G','Q','K','num'))
    sl, sr = g['RR'][3][2], g['RR'][2][2]
    X = P([0,1])
    N = numer - Q*Q*(sl*(-K[2])*(g['xp']-X)+sr*K[2]*(X-g['xm']))
    reg, rem = divmod(N,K)
    assert all(v.contains(0) for v in rem.coeffs())
    g['Nreg'] = ((reg-m*G*Q.derivative()-sl*m*Q.derivative()*Q)*(g['xp']-X)
                 + (sl-sr)*Q*Q)
    g['Dreg'] = Q*Q*(g['xp']-X)
    x = arb('-.5')
    val = numer(x)/(Q(x)**2*K(x))-m*G*Q.derivative()(x)/Q(x)**2
    val -= sl*(K.derivative()(x)/K(x)+m*Q.derivative()(x)/Q(x))
    assert val.overlaps(g['Nreg'](x)/g['Dreg'](x))


def common(g, witness):
    yp = g['Yp']
    jump = g['B'](g['xp']) + Arc(g,'jump',yp,3*yp/4).run(witness)
    top = Arc(g,'top',arb(0),-g['U'](g['xm'])).run(witness)
    assert arb('-.003') < jump < arb('-.002')
    return jump,top


def test(g, offset, x, witness=None):
    jump, top = offset
    m, q = g['m'], g['q']
    z = g['Q'](x)
    k = g['kz'] = -g['K'](x)
    F = z.log()+k.log()/m
    if g.get('check'):
        a = read_num(witness['a'])
    else:
        a0 = _root(lambda b: (b/z)**m*(q*(1-b)-1)-k, arb('.11'), z)
        a = dyadic(a0,600)
    assert arb('.1')<a<z and arb('.112')<F.exp()<arb('.65')
    assert arb('-.91')<x<arb('-.5')
    if witness is not None:
        witness.update(l=num(x),a=num(a))
    if z < g['Yp']:
        jump *= Arc(g,'ratio',g['Yp'],z).run(witness)/k
    else:
        assert g['Yp'] < z/4
        jump = arb(0)
    low = Arc(g,'low',a,z).run(witness)
    base = Arc(g,'base',z,3*z/4).run(witness)/k
    patch = Arc(g,'patch',z,g['Ym']).run(witness)
    wall = Arc(g,'wall',x,g['xm']).run(witness)
    wall += g['B'](x)/(-k)-g['RR'][3][2]-g['G']/g['Ym']
    return F, jump+low-base+patch+wall+top


def refine(g, offset, i):
    z = arb(['.114283626142','.634596314226'][i])
    x = _root(lambda y: g['Q'](y)*(-g['K'](y))**(1/g['m'])-z, arb('-.91'),arb('-.5')).mid()
    prev = x+rad10(11)
    _, y0 = test(g,offset,prev)
    for _ in range(8):
        _, y = test(g,offset,x)
        if abs(y)<rad10(46):
            return x
        prev, x, y0 = x, (x-y*(x-prev)/(y-y0)).mid(), y
    raise ValueError('Probe selection failed')


def report(w):
    arcs = [k for k in w if isinstance(w[k],list)]
    lengths = [len(w[k]) for k in arcs]
    terms = sum(len(v) for k in arcs for c in w[k] for v in c.values() if isinstance(v,list))
    print(' panels',dict(zip(arcs,lengths)),'coefficients',terms,flush=True)
    return sum(lengths)


def emit(name, obj):
    path = Path(__file__).with_name(name+'.json')
    path.write_text(json.dumps(obj,separators=(',',':')),encoding='utf-8')


def read(name):
    return json.loads(Path(__file__).with_name(name+'.json').read_text(encoding='utf-8'))


def run(args):
    g = get()[1]
    ctx.dps = 340
    regular(g)
    g.update(check=args.check,tol=rad10(args.digits),jtol=rad10(args.digits+5))
    ctx.cap = args.cap
    w = read('early_common') if args.check else {}
    offset = common(g,w)
    print('common jump and top',*[e.str(12) for e in offset],flush=True)
    count = report(w)
    if args.emit:
        emit('early_common',w)
    for i in args.index or [0,1]:
        if args.check:
            loaded = read('early%d'%i)
            assert len(loaded)==2
            probes = [read_num(w['l']) for w in loaded]
        else:
            fast = dict(g,tol=rad10(64),jtol=rad10(70))
            ctx.cap = 84
            center = refine(fast,offset,i)
            print('left center',center.str(51),flush=True)
            ctx.cap = args.cap
            loaded = [{},{}]
            probes = [dyadic(center+sig*rad10(args.width),220) for sig in (-1,1)]
        rows, checks = [], []
        for x,w in zip(probes,loaded):
            F, v = test(g,offset,x,w)
            checks.append((F,v))
            print(' t',F.exp().str(12),' F',F.str(12),' value',v.str(9),flush=True)
            count += report(w)
            rows.append(w)
        (f0,v0),(f1,v1) = checks
        slope = (v1-v0)/(f1-f0)
        assert v0*v1<0 and f0<f1 and abs(slope)>10**33*(f1-f0)+rad10(7)
        if args.check or args.emit:
            sign = (-1)**i
            assert args.digits>=105 and f1-f0<rad10(38)
            assert -sign*v0>15*rad10(43) and sign*v1>15*rad10(43)
            assert 2*rad10(42)/(f1-f0)>10**33*(f1-f0)+rad10(5)
        print(' dF',(f1-f0).str(8),' secant',slope.str(8),flush=True)
        if args.emit:
            emit('early%d'%i,rows)
    print('total panels',count,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index',type=int,nargs='*',choices=range(2))
    parser.add_argument('--cap',type=int,default=138)
    parser.add_argument('--digits',type=int,default=108)
    parser.add_argument('--width',type=int,default=40)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit',action='store_true')
    mode.add_argument('--check',action='store_true')
    run(parser.parse_args())
