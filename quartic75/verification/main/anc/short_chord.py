"""Integer interval check for the algebraic Taylor coefficients of the short chord.

Run with python -I -B short_chord.py. See lean/README.txt for the kernel proof.
Uses only the standard library and coefficients.json.
"""
from hashlib import sha256
from json import loads
from math import comb, factorial, isqrt
from pathlib import Path
import sys

BITS = 1200
S = 1 << BITS
DATA = Path(__file__).resolve().with_name('coefficients.json')
DIGEST = '03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c'
FLOORS = (-51289435781, 21972394288281, -738392025742242, 4859503075397657,
          -8606777639420878, 4529882968116251, -661756816211766, 18536605496127)


def ceil_div(a, b):
    return -((-a) // b)


class I:
    """Closed interval [lo/S, hi/S]. All operations round outwards."""
    products = reciprocals = 0

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        if isinstance(b, int):
            return I(self.lo + b*S, self.hi + b*S)
        return I(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, int):
            return I(self.lo*b, self.hi*b) if b >= 0 else -self*(-b)
        I.products += 1
        p = (self.lo*b.lo, self.hi*b.lo, self.lo*b.hi, self.hi*b.hi)
        return I(min(p) >> BITS, -((-max(p)) >> BITS))

    __rmul__ = __mul__

    def div(self, n):
        assert isinstance(n, int) and n > 0
        return I(self.lo // n, ceil_div(self.hi, n))

    def inv(self):
        I.reciprocals += 1
        assert self.lo > 0 or self.hi < 0
        return I(S*S // self.hi, ceil_div(S*S, self.lo))

    def sqrt(self):
        assert self.lo > 0
        return I(isqrt(S*self.lo), isqrt(S*self.hi) + 1)

    def mid(self):
        v = (self.lo + self.hi) // 2
        return I(v, v)

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def display(self):
        """Short decimal interval with both endpoints rounded outwards."""
        assert self.mag() > 0
        n = len(str(self.mag())) - len(str(S)) - 12
        a, b = 10**max(-n, 0), S*10**max(n, 0)
        return f'[{self.lo*a // b}, {ceil_div(self.hi*a, b)}] 10^{n}'


def decimal(s):
    """Enclose a signed decimal, using its first 390 fractional digits."""
    if s.startswith('-'):
        return -decimal(s[1:])
    whole, _, digits = s.partition('.')
    assert whole.isdigit() and (not digits or digits.isdigit())
    part = digits[:390]
    n, d = int(whole + part), 10**len(part)
    return I(S*n // d, ceil_div(S*(n + (len(digits) > len(part))), d))


def read_input():
    raw = DATA.read_bytes().replace(b'\r\n', b'\n').replace(b'\n', b'\r\n')
    assert sha256(raw).hexdigest() == DIGEST
    data = loads(raw.decode('ascii'))
    p, q, d, t, m = [decimal(data['geometry'][k]) for k in ('p','q','d','t','m')]
    it = (1+t*t).inv()
    c, e = (1-t*t)*it, 2*t*it
    assert 0 < p.lo and p.hi < q.lo and 0 < m.lo
    om = list(map(decimal, data['omega']))
    assert len(om) == 11
    scale = decimal(data['ordinary_scale'])
    assert 0 < scale.lo <= scale.hi < 3*S // 10**22
    return p, q, d, c, e, m, om, scale


# Coefficient lists in ascending order. A caller supplies the needed length
# for a quotient. Products with a specified length are truncated.
def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [x+y for x,y in zip(a,b)] + a[len(b):]


def times(s, a):
    return [s*x for x in a]


def mul(a, b, length=None):
    limit = len(a)+len(b)-1
    out = [0] * min(limit, length or limit)
    for i, x in enumerate(a[:len(out)]):
        for j, y in enumerate(b[:len(out)-i]):
            out[i+j] += x*y
    return out


def deriv(a):
    return [i*a[i] for i in range(1,len(a))]


def quotient(a, b, length):
    h = b[0].inv()
    r = []
    for i in range(length):
        x = a[i] if i < len(a) else 0
        r.append((x - sum(b[j]*r[i-j] for j in range(1,min(i+1,len(b))))) * h)
    return r


def quadratic(a, x):
    return add([a[0]], mul(x, add([a[1]], times(a[2],x))))


def conics(p, q, d, c, e):
    V = 1-d*d
    K0 = 1-(p*e*e+q*c*c)*d*d
    K1 = 2*(q-p)*c*e*d
    K2 = -(p*c*c+q*e*e)
    return V, K0, K1, K2


def wall(p, q, d, c, e, m):
    V, K0, K1, K2 = conics(p,q,d,c,e)
    # R = m Q' K + Q K'. The critical point is its central root.
    A, B, C, D = V*K1, 2*(V*K2-m*K0), -(2*m+1)*K1, -2*(m+1)*K2
    def R(x):
        return ((D*x+C)*x+B)*x+A
    def dR(x):
        return (3*D*x+2*C)*x+B

    x = decimal('0.0045').mid()
    for _ in range(10):
        x = (x - R(x)*dR(x).inv()).mid()
    # Newton only proposes the box. The signs are the proof.
    r = max(1 << 24, S // 10**375)
    lo, hi = x.lo-r, x.hi+r
    assert 0 < lo < hi and 200*hi < S
    assert R(I(lo,lo)).lo > 0 > R(I(hi,hi)).hi
    return center(I(lo,hi),V,K0,K1,K2,d,c,e)


def center(xi, V, K0, K1, K2, d, c, e):
    Q = [V-xi*xi, -2*xi, -1]
    K = [(K2*xi+K1)*xi+K0, 2*K2*xi+K1, K2]
    U, W = [c*xi+e*d,c], [e*xi-c*d,e]
    assert Q[0].lo > 0 and K[0].lo > 0 and K[2].hi < 0
    assert U[0].lo > 0 > W[0].hi
    return [xi,1], Q, K, U, W


def rows(x, Q, K, U, W, m, delta, om, n):
    """F' and B_l for l=0,...,n as defined in README.md."""
    A1, A2 = quadratic(om[:3],Q), quadratic(om[3:6],Q)
    x2 = mul(x,x)
    T = add([om[7]], mul(x,quadratic(om[8:],x2)))
    E = add(mul(A1,W), times(-1,mul(A2,U)))
    F = add(times(m,add(E,times(-om[6],K))), times(-1,T))
    QK = mul(Q,K)
    Fprime = deriv(quotient(F,QK,2*n))
    Q2K = mul(Q,QK)
    def side(a, X, sign):
        H = quadratic([(m-1)*a[0], m*a[1], (2*m+3).div(2)*a[2]],Q)
        num = mul(mul(deriv(Q),H), X)
        b = quotient(num,Q2K,2*n-1)
        yield b
        den = times(sign*delta,mul(X,X))
        for l in range(1,n+1):
            size = 2*(n-l)+1
            b = quotient(mul(K,b,size),den,size)
            yield b

    B = [add(w,times(-1,u)) for w,u in zip(side(om[:3],W,-1),side(om[3:6],U,1))]
    return Fprime, B


def level(Q, K, m, n):
    """Coefficients of b(y)=(f_w(xi)-f_w(xi+y))/y^2."""
    nu = m.inv()
    fp = add(quotient(deriv(Q),Q,2*n), times(nu,quotient(deriv(K),K,2*n)))
    assert fp[0].lo <= 0 <= fp[0].hi
    b = [(-fp[k+1]).div(k+2) for k in range(2*n-1)]
    assert b[0].lo > 0
    return b


def gamma(j,l):
    """j! times [s^j] exp(s)*(exp(-s)-1)^l."""
    return sum((-1)**(l-r)*comb(l,r)*(1-r)**j for r in range(l+1))


def coefficients(n, p, q, d, c, e, m, om, frame=None, label=lambda name, row: None):
    """Return c_3,...,c_{2n+1} by exact integration of Taylor monomials."""
    x, Q, K, U, W = frame or wall(p,q,d,c,e,m)
    b = level(Q,K,m,n)
    Fprime, B = rows(x,Q,K,U,W,m,q-p,om,n)
    label('b',b)
    label('Fp',Fprime)
    for l,w in enumerate(B):
        label(f'B{l}',w)
    bi = b[0].inv()
    bnorm = times(bi,b[1:])
    # Binomial(1/2,l) has denominator dividing 4^l.
    z = [1]
    for l in range(1,n+1):
        num = (6-4*l)*z[-1]
        assert num % l == 0
        z.append(num // l)
    mj = [1]
    for j in range(1,n+1):
        mj.append((mj[-1]*m).div(j))

    C = [0]*n
    p0 = b[0].sqrt().inv()
    for k in range(n):
        # P(y) = b(y)^(-k-1/2).
        P = [p0]
        for h in range(1,2*k+1):
            t = sum(((1-2*k)*i - 2*h)*bnorm[i-1]*P[h-i]
                    for i in range(1,h+1))
            P.append(t.div(2*h))
        p0 *= bi
        label(f'P{k}',P)
        def dot(w):
            return sum(P[2*k-i]*w[i] for i in range(2*k+1))
        dots = [dot(B[l]) for l in range(n-k+1)]
        label(f'dot{k}',dots)
        for j in range(1,n-k+1):
            v = sum(4**(j-l)*gamma(j,l)*z[l]*dots[l] for l in range(j+1))
            t = mj[j]*v.div(4**j)
            if j == 1:
                t -= dot(Fprime)
            # Integral from -1 to 1 of r^(2k)*(1-r^2)^j.
            a = 2**(2*j+1)*factorial(2*k)*factorial(j)*factorial(k+j)
            h = factorial(k)*factorial(2*k+2*j+1)
            C[k+j-1] += (a*t).div(h)
    return C


def scale_power(y, a, j):
    # Multiplying a tiny scale repeatedly into the large prefactor avoids
    # underflow of a^j in fixed-point arithmetic.
    for _ in range(j):
        y *= a
    return y


def main():
    if not __debug__:
        raise RuntimeError('Do not disable assertions.')
    I.products = I.reciprocals = 0
    p, q, d, c, e, m, om, scale = read_input()
    vals = coefficients(12,p,q,d,c,e,m,om)
    print('Input SHA-256',DIGEST)
    print('k    enclosure of c_k    floor(10^396 * a_*^k * c_k)')
    D = []
    for i, v in enumerate(vals):
        k = 2*i+3
        w = scale_power(10**386*v,scale,k)
        D.append(w)
        s = ''
        if i < len(FLOORS):
            lo = FLOORS[i]
            assert lo*S < 10**10*w.lo <= 10**10*w.hi < (lo+1)*S, k
            s = str(lo)
        print(f'{k:2d}   {v.display()}   {s}')
    # Tail for both normalized tests, conditional on the paper's disk bound.
    a = 2000*scale                   # 6*a_*/R for R=3/1000
    assert 10*a.hi < S
    upper = sum(k*6**(k-3)*D[i].mag() for i,k in enumerate(range(3,26,2)) if k>=19)
    upper += scale_power(54*10**386,a,27).hi
    assert upper*10**17 < S
    print('Upper bound on the tail expression',I(upper,upper).display())
    # DYSeries uses the weaker large-degree bound 16000^k and keeps the
    # original positive tail term in the comparison.
    upper += scale_power(54*10**386,96000*scale,27).hi
    assert upper*10**23 < 1542*S
    print('Upper bound with the additional DYSeries term',I(upper,upper).display())
    print('All eight floors and both finite tail inequalities passed.')
    print(f'{BITS} bits, {I.products} interval products, {I.reciprocals} reciprocals.')


if __name__ == '__main__':
    if sys.argv[1:] == ['--2048']:
        BITS = 2048
        S = 1 << BITS
    elif sys.argv[1:]:
        raise SystemExit('Usage: python -I -B short_chord.py [--2048]')
    main()
