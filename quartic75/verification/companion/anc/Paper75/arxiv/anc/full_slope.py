"""C^1 comparison on the sixteen full-oval windows."""
from flint import arb, arb_poly
from chords import RADIUS

CENTERS = (9802, 29028, 47140, 63439, 77301, 88192, 95694, 99518)
SCALE_FACTOR = '69925.17016450179702994941171469148800'

def t16(z):
    for _ in range(4):
        z = 2*z*z-1
    return z

def verify(a, c, D):
    assert len(CENTERS)==8
    assert len(D)==12 and len(c)==12
    scale = arb(SCALE_FACTOR)*a**16/32768
    assert arb('1e-345')<scale<arb('3e-345')
    z = arb_poly([0,1])
    u = (1+z)*a
    P = sum(d*u**(2*j) for j,d in enumerate(D))
    P += sum(d*((-1)**(j+1)*(2*j+3)*arb('.25'))*u**(2*j+1)
             for j,d in enumerate(c))
    B = -P*(1/scale)-t16(z)
    norm = sum((1+i)*abs(b) for i,b in enumerate(B))
    assert all(abs(b)<arb('1e-9') for b in B)
    assert norm<arb('1e-6')
    # Independent coefficient bounds for ContactData in Lean.
    # The targets are the coefficients of T16(x-1), indexed from x^0.
    h = t16(z - 1)
    for j in range(12):
        r = arb('7.4e-14') if j == 8 else arb('1e-19')
        even = -D[j]*a**(2*j)/scale
        odd = (-1)**j*(2*j+3)*c[j]*a**(2*j+1)/(4*scale)
        assert abs(even - h[2*j]) < r
        assert abs(odd - h[2*j+1]) < arb('1e-19')
    print('12 even coefficient bounds for Lean and 12 odd cross-checks passed.',flush=True)
    w = 3*a  # outer edge of the Cauchy disc |z| <= 2
    tail = 2*arb('1e32')*(200000*w*w)**12+100*(w/arb(RADIUS))**27/w**2
    assert tail/scale < arb('1e-6')
    # Full range of the actual (real) return, and upper bound on the
    # size of its perturbative error after normalization and the chain rule.
    assert (arb('.001')*a)**2>arb('1e-50') and (2*a)**2<arb('1e-10')
    assert 4*a*a<1 and arb('1e-50000')/scale<arb('1e-6')
    prev = arb('-.999')
    for k in [-i for i in reversed(CENTERS)]+list(CENTERS):
        mid = arb(k)/100000
        l,r = mid-arb('.001'),mid+arb('.001')
        assert prev<l<r<arb('.999')
        A,B = t16(l),t16(r)
        assert A*B<0 and abs(A)>arb('.015') and abs(B)>arb('.015')
        assert abs(t16(mid))<arb('.001')
        prev = r
    print('T16 weighted coefficient error',norm.str(9),flush=True)
    print('Normalized Cauchy tail bound', (tail/scale).str(9),flush=True)
    print('16 disjoint windows, opposite endpoint signs and absolute slope >14.',flush=True)
