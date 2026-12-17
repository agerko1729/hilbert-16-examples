"""Check the scalar bounds of clearance.tex for the fixed rational field.

Run python -I -B clearance.py --reference to include the paper's Arb
enclosure of the signed reference. All other checks use exact rationals.
The geometric and flow arguments are in clearance.tex.
"""
import argparse
import hashlib
from pathlib import Path
import sys

from flint import fmpq as F

ANC = Path(__file__).resolve().parents[2] / "Paper75" / "arxiv" / "anc"
DIGEST = "03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c"
sys.path.insert(0, str(ANC))
from inputs import inputs, rational
from regular import regular


def power(n):
    return F(10) ** n


def check_scalars():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions.")
    blob = (ANC / "coefficients.json").read_bytes()
    blob = blob.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
    assert hashlib.sha256(blob).hexdigest() == DIGEST
    p, q, d, c, e, m, om, data = inputs()
    y = list(map(rational, data["Y"]))
    assert len(y) == 7 and 0 < y[6] < 1
    assert F(1025, 1000) < p < q < 13 and 0 < d < F(26, 100)
    assert c*c + e*e == 1 and 735 < m < 736
    assert len(om) == 11 and max(map(abs, om)) < 6
    uU, uW, r, s = regular(p, q, m, om, y[:6])
    assert max(map(abs, [uU, uW] + r + s)) < 10**16
    # Upper bounds for the sums of the absolute coefficients in U,W.
    om_sum = (abs(om[0])+abs(om[3])
              + 3*(abs(om[1])+abs(om[4]))
              + (9+6)*(abs(om[2])+abs(om[5]))
              + 2*(p+q)*abs(om[6]))
    assert om_sum < 900
    assert 2*(1+3+27)*10**16 < 10**18

    # E is an upper bound on epsilon. Its much smaller denominator suffices
    # in every estimate. Keep the true exponent N in the logarithm.
    N = -data["epsilon_power"]
    assert N == 50_000_000 and N > 50_000
    E = power(-50_000)
    M, k, u, g = F(1001, 1000), power(-6), power(-16200), power(-17800)
    Q0, wall, h0 = F(2, 100), F(1, 1000), power(-24)
    correction = 10**17 * E
    assert 1+2*10**9*E < M**2 < 2 and M+d < 2 and m*E < 1
    assert 2*10**16*M + 30 < 10**17
    assert 1+q*M**2+correction < 15 and 2*q*M+correction < 30
    assert 2*M < 3
    assert 6*(1+M+M**3+M**5) < 30
    assert 6*(1+3*M**2+5*M**4) < 100
    assert (10**18+6)*M**4 < 2*10**18
    assert 900*M**4 + 2*10**18*E < 1000 and 15+30*E < 16
    assert 15*3 + 30/m + 1000*E < 100
    assert 1000 + 100/m + 30*3 < 10**4
    assert 24*M < 30 and 30*m*2*10**4 < 10**9
    assert 2*correction < 10**18*E
    assert g/10 + (10**18+10**9)*E < g

    # Away from both conics, small J puts the orbit below epsilon squared.
    # Use exp(v) >= 1+v and log(10)<3.
    assert correction < wall*k/2 and 2*g/(k*wall**736) < F(1, 10)
    assert 1-2*m*E*N*3 > F(1, 2)
    assert wall*k/(2*E)-100 > 10**10
    assert (1-wall)*p-1-correction > Q0
    assert -2*(1-wall)+2*d < -F(147, 100)
    assert wall*30*(M+d)/m < power(-4) and 16+1000*(M+d) < 3000
    assert Q0*F(147, 100)-power(-4)-3000*E > 0
    assert d+E**2 < F(27, 100)
    assert 1-wall-F(27, 100)**2 > F(9, 10)**2
    assert F(9, 10)*10**10 > F(27, 100)*100

    # The two roots on L=0, the disjoint patches and the first passage.
    a = p*c*c+q*e*e
    bc = (q-p)*c*e*d
    f0 = 1-(p*e*e+q*c*c)*d*d
    assert 1 < a < 13 and f0 > F(12, 100) and bc*bc+a*f0 > 1
    assert f0 > 30*E**2
    assert 1-(1+k)/p > Q0 and 1+2*u < M
    assert 2*(k+60*u+u/10) < 2/a
    assert 2*q*(k+62*u) < 1
    assert 3*(k+correction)+correction/m+1000*E < 4*k
    assert Q0/736 -4*k > power(-5)
    assert 10**10 > 100*30

    # On t>=u, use |exp(v)-1| <= 2|v| for |v| <= 1/2.
    assert 736*16200*3*E < F(1, 2) and 2*736*16200*3 < 10**9
    assert 10**9*E < F(1, 2) and 10**18*E < g
    assert 4*g/Q0**736 < u/100 < k
    assert 1-k > F(1, 4) and 2*M*u/100 < u/10
    err = 2*M**2*(u/100+correction)+M*(correction/m+1000*E+16*E/u)
    assert err < u < power(-5) < 2*Q0*(1-k)/736
    assert 4*(1+30) < 10**3

    # The reference bound uses the paper's normalized enclosure.
    # --reference recomputes it instead of assuming that certificate.
    ref = power(-16100)
    assert 1-1/q > F(9, 10)
    assert F(99, 100)*F(9, 10)**735*power(-16000) > ref
    assert (10**13+2*10**18)*E < u
    assert 735*3*1000 + 4*900*M**3 < 10**8
    assert 2*F(22, 7) < 7 and 30+7 < 40
    assert 30 + 10**8*40 + 10**4*(2+10**3) < 10**15

    # The orbit length in each shell scales with the shell's lower edge.
    num_shells = 16194
    assert u*power(num_shells) == k
    assert correction < h0*k/2 and correction < Q0*u/2
    assert 12*(2*(1+30)+1) < 10**3 and 12*(2*(10+30)+1) < 10**3
    assert 2*10**4 / Q0**2 < 10**8
    rest = (30*2*10**4*(h0**733+g/(h0**2*k))
            + 2*10**7*u + num_shells*10**11*g)
    assert rest < power(-16150)
    assert 6*10**15*u + power(-16150) < ref

    # Consequences of the lower bound on w Q^m |K|.
    assert (g/10)/30 > power(-17803) and 25*m > 17803
    assert (g/10)/2-correction > power(-17802)
    assert g/10-2*correction > power(-17802)
    print("Exact scalar bounds for clearance.tex passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true",
                        help="also recompute the signed reference in Arb")
    args = parser.parse_args()
    check_scalars()
    if args.reference:
        import check
        check.reference()
    else:
        print("Using the paper's reference enclosure. Add --reference to verify it.")


if __name__ == "__main__":
    main()
