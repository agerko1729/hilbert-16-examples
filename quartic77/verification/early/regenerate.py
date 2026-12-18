"""Reproduce the integer polynomial inputs for the three early peak windows.

The numerical search and polynomial proposals are adapted from quartic75's
development/Exterior75/pe_witness.py and development/Late75/residuals.py.
The formal proof independently checks the resulting residuals with integers.
"""
import argparse
import sys
from pathlib import Path

from flint import arb, arb_poly as P, arb_series as S, ctx

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import contours20
import params
from render_early import render

SOURCE = HERE.parents[1] / "formal" / "lean" / "Quartic77" / "Early"


def rad10(n):
    return arb(10)**(-n)


def abssum(poly):
    return sum(map(abs, poly.coeffs()), arb(0)).upper()


def dyadic(x, bits):
    size = arb(2)**bits
    y = (x.mid()*size + arb(1)/2).floor()/size
    assert y.is_exact()
    return y


def num(x):
    return int((x * 2**1200).fmpz())


def coeff(x):
    return [num(y) for y in x.coeffs()]


def sample(poly, tol):
    bits = -int(float(tol.log()/arb(2).log())) + 48
    return P([dyadic(x, bits) for x in poly.coeffs()])


def eval_quad(coefs, z):
    return (coefs[2]*z + coefs[1])*z + coefs[0]


def peval(poly, x):
    p = 0
    for c in reversed(poly.coeffs()):
        p = x*p + c
    return p


def _root(fn, left, right):
    """Bisection as in quartic75/verification/main/anc/late_slope.py."""
    left, right = arb(left).mid(), arb(right).mid()
    sign = 1 if fn(right) > 0 else -1
    assert left < right and sign*fn(left) < 0 < sign*fn(right)
    for _ in range(ctx.prec - 40):
        mid = ((right + left)/2).mid()
        v = sign*fn(mid)
        if v > 0:
            right = mid
        elif v < 0:
            left = mid
        else:
            break
    return left.union(right)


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

    def run(self, witness):
        data, head = [], self.start
        moments = dict(f=arb(0), g=arb(0))
        for h, c in self.panels(arb(0), arb(1)):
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
    x = arb('-.35')
    val = numer(x)/(Q(x)**2*K(x))-m*G*Q.derivative()(x)/Q(x)**2
    val -= sl*(K.derivative()(x)/K(x)+m*Q.derivative()(x)/Q(x))
    assert val.overlaps(g['Nreg'](x)/g['Dreg'](x))


def common(g, witness):
    yp = g['Yp']
    jump = g['B'](g['xp']) + Arc(g,'jump',yp,3*yp/4).run(witness)
    top = Arc(g,'top',arb(0),-g['U'](g['xm'])).run(witness)
    assert arb('-.003') < jump < arb('-.001')
    return jump,top


def test(g, offset, x, witness=None):
    jump, top = offset
    m, q = g['m'], g['q']
    z = g['Q'](x)
    k = g['kz'] = -g['K'](x)
    F = z.log()+k.log()/m
    a0 = _root(lambda b: (b/z)**m*(q*(1-b)-1)-k, arb('.048'), z)
    a = dyadic(a0,600)
    assert arb('.04')<a<z and arb('.049')<F.exp()<arb('.79')
    assert arb('-.94')<x<arb('-.35')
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
    z = arb(['.0490344896128834537484944','.470637418176650712207010','.787715153298569196876734'][i])
    x = _root(lambda y: g['Q'](y)*(-g['K'](y))**(1/g['m'])-z, arb('-.94'),arb('-.35')).mid()
    prev = x+rad10(11)
    _, y0 = test(g,offset,prev)
    for _ in range(8):
        _, y = test(g,offset,x)
        if abs(y)<rad10(46):
            return x
        prev, x, y0 = x, (x-y*(x-prev)/(y-y0)).mid(), y
    raise ValueError('Probe selection failed')


def generate():
    """Select six endpoints and propose all panel polynomials in memory."""
    ctx.dps = 500
    geom, xi, om, _ = params.parameters()
    g = contours20.model(geom, arb(2789), om, xi)
    ctx.dps = 340
    regular(g)
    g.update(tol=rad10(108), jtol=rad10(113))
    ctx.cap = 138
    shared = {}
    offset = common(g, shared)
    rows = {}
    for i, width in enumerate((1, 5, 20)):
        ctx.cap = 84
        center = refine(dict(g, tol=rad10(64), jtol=rad10(70)), offset, i)
        ctx.cap = 138
        values = []
        for j, sign in enumerate((-1, 1)):
            point = dyadic(center + sign * width * rad10(40), 220)
            witness = {}
            F, v = test(g, offset, point, witness)
            assert sign * (-1)**i * v > 15*rad10(43)
            print("t", F.exp().str(12), "score", v.str(9), flush=True)
            values.append((F, v))
            rows[f"{i}{j}"] = witness
        (f0, v0), (f1, v1) = values
        assert 0 < f1-f0 < rad10(38)
        assert abs((v1-v0)/(f1-f0)) > 2*rad10(4)
    rows["00"].update(shared)
    panels = sum(len(x) for row in rows.values() for x in row.values()
                 if isinstance(x, list))
    assert panels == 522
    print("Panels", panels)
    return rows


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true",
                      help="compare regenerated source with the committed files")
    mode.add_argument("--out", type=Path, metavar="DIR",
                      help="write the source to an empty directory")
    args = parser.parse_args()
    if args.out is not None and args.out.exists() and any(args.out.iterdir()):
        parser.error("the output directory must be empty")
    files = render(generate())
    if args.check:
        expected = {"Coordinates.lean", "Totals.lean"}
        for glob in ("Batch*.lean", "Results*.lean"):
            expected.update(p.name for p in SOURCE.glob(glob))
        if set(files) != expected:
            raise SystemExit(f"File list differs at {sorted(set(files) ^ expected)}")
        for name, content in files.items():
            if (SOURCE / name).read_text(encoding="utf-8") != content:
                raise SystemExit(f"Generated text differs in {name}")
        print(f"Matched all {len(files)} generated files.")
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        for name, content in files.items():
            with (args.out / name).open("xb") as stream:
                stream.write(content.encode("utf-8"))
        print(f"Wrote {len(files)} files.")


if __name__ == "__main__":
    main()
