"""Compare the two finite polynomials for the full central ovals.

Run python -I -B period_crosscheck.py --anc PATH after restoring the
Lean sources in PATH/lean with read_lean.py. This imports and runs
the Python verifier from PATH and needs python-flint. No Lean build
or regeneration of the seven large tables is needed.

The code uses the manuscript's analytic estimates and quadrature
implementation to enclose the Taylor coefficients. The comparison
does not establish equality of period functions or orbit images.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

from flint import arb, arb_poly


def unique(pattern, source):
    found = re.findall(pattern, source, re.M)
    if len(found) != 1:
        raise ValueError("Expected one match for " + pattern)
    return found[0]


def read_model(folder):
    src = (folder / "FOChebValues.lean").read_text("utf8")
    arith = (folder / "FOChebArithmetic.lean").read_text("utf8")

    def coefficients(name):
        data = unique(r"^def " + name + r" : List ℤ :=\s*\[([0-9,\s-]+)\]", src)
        vals = [int(t) for t in data.split(",")]
        assert len(vals) == 16
        return vals

    assert "OK pCoeffs vCoeffs (2^2240)" in src
    assert "def size : ℝ := (n:ℝ)/m" in arith
    numerator = int(unique(r"^def n : ℤ := (\d+)$", arith))
    places = int(unique(r"^def m : ℤ := 10\^(\d+)$", arith))
    assert numerator > 0 and places == 367
    return coefficients("pCoeffs"), coefficients("vCoeffs"), numerator, 10**places


def weighted(poly):
    return sum(((j+1)*abs(v) for j, v in enumerate(poly)), arb(0))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anc", type=Path, required=True, help="restored anc directory")
    anc = parser.parse_args().anc.resolve()
    raw = (anc / "coefficients.json").read_bytes().replace(b"\r\n", b"\n")
    digest = sha256(raw.replace(b"\n", b"\r\n")).hexdigest()
    assert digest == "03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c"
    p, v, n, den = read_model(anc / "lean/Quartic75/Full")
    if not (anc / "check.py").is_file():
        raise FileNotFoundError(anc / "check.py")
    sys.path.insert(0, str(anc))
    import check

    h, g, m, omega, xi, a, Y = check.get()
    z = arb_poly([0, 1])
    r = (1+z)*arb(".5")
    S = arb(check.full_slope.SCALE_FACTOR)*a**16/32768
    two_pi = 2*arb.pi()
    size = arb(n)/den
    rel = abs(two_pi*S-size)/size
    print("Relative difference of the two scales", rel.str(14), flush=True)
    assert rel < arb("2.28e-24")

    L = sum(x*r**(2*j) for j, x in enumerate(p))
    L += arb.pi()*sum(x*r**(2*j+1) for j, x in enumerate(v))
    L *= 1/(arb(2)**2240)
    err = weighted(-L*(1/size)-check.full_slope.t16(z))
    print("Weighted Chebyshev error with the Lean scale", err.str(14), flush=True)
    assert err < arb("4.35e-8")

    check.chords.circle(g)
    c = check.periods.jets(h, m, xi, omega)
    nu = 1/m
    ft = g["Q"](xi).log()+nu*g["K"](xi).log()
    check.periods.domain(h, omega, nu, ft)
    print("Computing eight columns with 10,240 nodes.", flush=True)
    rows = check.periods.columns(h, omega, nu, ft, n=10240, depth=12)
    assert len(c) == len(rows) == 12 and len(Y) == 7
    D = [sum(x*y for x, y in zip(row, Y+[arb(1)], strict=True)) for row in rows]
    check.full_slope.verify(a, c, D)
    u = (1+z)*a
    P = sum(x*u**(2*j) for j, x in enumerate(D))
    P += sum(x*((-1)**(j+1)*(2*j+3)*arb(".25"))*u**(2*j+1)
             for j, x in enumerate(c))
    diff = weighted((P*two_pi-L)*(1/(two_pi*S)))
    print("Upper bound on the common-scale weighted difference", diff.upper().str(15))
    assert diff < arb("2.37e-112")
    print("Both finite polynomial approximations agree within the stated tolerance.")


if __name__ == "__main__":
    main()
