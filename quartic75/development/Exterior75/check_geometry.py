"""Rational verification of constants and level labels in charts.txt.

Reads the five original input rationals. Uses no floating-point arithmetic
in the tests. Brackets are transcribed from low_slope.tex and late_slope.tex.
"""
import json
from fractions import Fraction as R
from pathlib import Path

path = Path(__file__).resolve().parents[1] / "Paper75/arxiv/anc/coefficients.json"
data = json.loads(path.read_text(encoding="ascii"))["geometry"]
p, q, d, t, m = (R(data[s]) for s in ("p", "q", "d", "t", "m"))
c, e = (1 - t*t)/(1 + t*t), 2*t/(1 + t*t)
a = p + q*e**2/c**2
u0 = q*e*d/(a*c**2)
k0 = 1 - p*q*d**2/(a*c**2)
vref = R(".48")
l = vref - u0
kref = a*vref**2 - k0
Qref = 1 - (1 + kref)/q - (1 - p/q)*l**2
A = 1 - 1/q

assert c*c + e*e == 1
assert R("1.025") < p < R("1.026") and R("12.53") < q < R("12.54")
assert R(".257") < d < R(".258") and 735 < m < 736
assert R(".93") < c < R(".94") and R(".36") < e < R(".37")
assert R("2.94") < a < R("2.96") and R(".66") < k0 < R(".67")
assert R(".46") < u0 < R(".461")
assert R(".475")**2 < k0/a < R(".476")**2
assert (u0 + R(2, 3)*l)**2 < k0/a
assert R(".013") < kref < R(".014") and R(".918") < Qref < R(".920")
assert R(".26") < 1 - (p*e**2 + q*c**2)*d*d < R(".28")


def small_log(x):
    # On [1,2], the series for log x after 25 terms has remainder
    # smaller than 2*(1/3)^51/(51*(1-1/9)). Pre-rounding x downward
    # changes log x by less than 10^-20 by the derivative bound.
    assert 1 <= x <= 2
    y = R(x*10**20//1, 10**20)
    z = (y-1)/(y+1)
    a = 2*sum(z**(2*i+1)/(2*i+1) for i in range(25))
    return a, a + R(2,10**20)


ln2 = small_log(R(2))


def log(x):
    n = 0
    while x < 1:
        x *= 2
        n -= 1
    while x > 2:
        x /= 2
        n += 1
    lo, hi = small_log(x)
    a, b = sorted(v*n for v in ln2)
    return lo+a, hi+b


def show(name, h):
    print(name, *("{:.12g}".format(float(k)) for k in h))


ref = tuple(a+b/m for a,b in zip(log(Qref),log(kref)))
jref = tuple(m*a+b for a,b in zip(log(Qref/A),log(m*kref/(q-1))))
assert R("-.091") < ref[0] and ref[1] < R("-.09")
assert R("-1.2911") < jref[0] and jref[1] < R("-1.2909")
show("F_ref", ref)
show("j_ref", jref)

for bounds in (("1.469e-22", "1.472e-22"), ("5e-6", "1e-5"), (".0022", ".0029")):
    x,y = map(R,bounds)
    h = -log(y)[1], -log(x)[0]
    assert R("5.8") < h[0] and h[1] < 51
    show("annulus", h)

for z in (".114283626142", ".634596314226"):
    h = ref[0]-log(R(z)+R("1e-11"))[1], ref[1]-log(R(z)-R("1e-11"))[0]
    assert R("5e-6") < h[0] and h[1] < R("2.1")
    show("lower middle", h)

for i,z in enumerate(("-75.70627064038781675", "-29.93241527904676026",
                      "-13.28538683087913432", "-5.88916958413717102",
                      "-2.51829202018896993", "-1.29645157246499150",
                      "-1.29522955479054395")):
    h = (jref[0]-R(z)-R("1e-17"))/m, (jref[1]-R(z)+R("1e-17"))/m
    assert R("5e-6") < h[0] and h[1] < (R(".0001") if i == 6 else R("2.1"))
    show("upper full" if i == 6 else "lower late", h)
