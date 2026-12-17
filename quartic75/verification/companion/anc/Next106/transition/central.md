# The central count for the specified rational field

The polynomial and all its coefficients, including
\(\epsilon=10^{-50\,000\,000}\), are those of
[Paper75](../../Paper75/arxiv/main.tex). This note gives
an upper count by exhaustion of regular section marks.
It uses the [thin-band and section result](fixed.md),
including the After75 assumptions stated there.

**Exactly 60 nonconstant periodic orbit images meet \(K>0\)
in the auxiliary chart.** They consist of 38 in \(L>0\)
and 22 in \(L<0\). All are among the hyperbolic cycles
counted in Paper75. By the escape result, all possible
additional cycles of this field must stay in \(K<0,Q>0\).
No upper bound for that region or for other fields follows.

The new computer-assisted parts use python-flint. Run from
this directory after the Paper75 and After75 checks.

    python -I -B sandwich.py
    python -I -B four.py
    python -I -B anchors.py
    python -I -B middle.py

All four commands passed with python-flint 0.9.0. The last
command covered the whole stated range on 268 intervals
using 15,823 nodes. Its optional --smoke checks six blocks,
and --disks only tests continuation radii. The prior
negative/low.py and negative/saddle.py checks also passed
with --reuse-reference. The proof uses the estimates in
this note. It has no Lean verification.

## Reduction to regular marks

In this note \(E=f_\epsilon^*\) is the starred energy and
\(t=e^E,\ h=t^m\) at a mark. Let \(v=\sqrt{f_\tau-E}\)
on the cut contours. Use \(\eta=10^{-10\,000}\) and
\(\delta=10^{-50\,000}\) as in fixed.md. By that argument
there are 16 uncut orbits and no other positive-conic
periodic orbit meeting \(E\ge f_\tau-2\eta\). Every
remaining positive-conic orbit is detected by the
[exterior section return](../../Paper75/arxiv/exteriorquant.tex)
on its side of the cut, with \(10^{-28}<t<e^{f_\tau-2\eta}\).
The lower bound follows from \(h>10^{-17802}\).

Let \(I(h)\) denote the lower central contour integral in the paper.
Take \(D\) to be the actual return displacement divided by
\(\sigma\) on the lower side, and the negative of that
displacement divided by \(\sigma\) on the upper side.
On each side \(D\) and its \(E\) derivative differ by less
than \(\delta\) from the corresponding quantities for
\(P=I(h)/h\). This is the exterior estimate, using the
vanishing uncut period. In the variable

\[
        j=\log(mh/(qA^{m+1})),\qquad A=1-1/q ,
\]

we have \(P_j+P=I'(h)\). Thus

\[
            \big|e^{-j}(e^jD)' - I'(h)\big|<2\delta
\tag{1}
\]

where the derivative on the left is in \(j\). In particular
one can prove uniqueness of zeros using the smoother integral
\(I'(h)\), with no high-precision subtraction of a reference.

| Section range, ordered by increasing energy | Zeros per side |
|---|---:|
| \(10^{-28}\le t\le .026\) | 2 |
| \(t\ge .026,\ v\ge .0021\) | 9 |
| \(6a_*\le v\le .0021\) | 4 |
| \(\sqrt{2\eta}\le v\le6a_*\) | 7 |

The last range is already exhausted by the sandwich and slope
arguments of fixed.md, which use the full interval through
\(6a_*\). We prove the remaining entries below. The signs at
abutting endpoints are strict. The 22 distinct zeros in the
table on each side already have existence and hyperbolicity
proofs in Paper75.

## Through \(t=.026\)

Use the [low and saddle estimates](../../After75/negative/RESULTS.txt)
for the lower central family. With \(L_0=1-1/p\),
on \(t\le L_0/2\) the **upper** pressure has \(E\) derivative
\(-m\mathcal R(t)+c(t)\), where \(-14000<c(t)<-13000\)
and \(-\mathcal R(t)\) is strictly positive and decreasing.
For \(u=1.546\cdot10^{-22}\), \(w=2\cdot10^{-22}\),
the reference contribution \(-m\mathcal R(t)\) exceeds
\(10^8\) through \(u\), and is below one from \(w\)
onwards. Between \(u,w\) the upper pressure stays above
\(10^5\) by the value at \(u\) and the derivative bound.
All inequalities keep enough strict margin for the exterior
estimate. Thus \(-D\) has at most one zero on either side
of the interval \([u,w]\) and none within it.

At \(L_0/2\) the lower pressure exceeds 8000, and the bound
\(I'(h)>3000\) holds from there through \(t=.026\).
Hence by (1) both versions of \(D\) stay positive there.
The scalar assertions for this part are in
[low.py](../../After75/negative/low.py) and
[saddle.py](../../After75/negative/saddle.py).

## Four pairs from \(v=.0021\) down to \(6a_*\)

Use the upper pressure \(C(-v^2)=\sum_{k=3,5,\ldots}c_k v^k\).
The script [four.py](four.py) checks the paper's complex
disk estimates with the larger radius \(R=.008\), obtaining
\(|c_k|\le R^{-k}\), and evaluates the coefficients through
\(N=151\). For completeness, revert the square root of the
wall drop in \(x-x_\tau\) to obtain \(x(v)\), as in
[chords.tex](../../Paper75/arxiv/chords.tex). Integrate the
wall differential in this variable from zero to \(v\).
For the arc integrate the differential there in the variable
\(z=Q_c+r(Q(x(v))-Q_c)\) from \(r=0\) to 1. Take twice
the odd part of wall minus arc. The arc integrand including
its segment differential has degree at most \(k-1\) in \(r\)
at order \(v^k\), by Taylor expansion about \(Q_c,v=0\).
Thus 76 Gauss–Legendre nodes give the exact jet. The first
12 entries are also compared with the paper's separate
construction using the \(U\) coordinate.

Normalize by \(c_{17}v^{17}\), where \(c_{17}>10^{-20}\).
Both the upper pressure and \(v\,dC(-v^2)/dv\), in this
normalization, have omitted tail below

\[
          4(N+2)(.0021/R)^{N+2}/(c_{17}\,.0021^{17})
                       <10^{-12}.
\]

This follows by summing a geometric bound for the odd terms.
The normalization is positive throughout. On the first
subrange \(6a_*\le v\le10^{-5}\) use the degree-seven
polynomial in \((a_*/v)^2\) from the terms through order 17
and subtract an absolute bound on all retained higher terms.
The result is greater than .0001. On the rest of the range
the terms below order 17 cost less than \(10^{-12}\)
in both tests. Use the polynomial of retained higher terms
including 17 in \(z=(v/.001)^2\). Its value and its transform
\(17P+2zP'\) respectively test the pressure and the derivative.
On the four intervals of radius .01 in \(z\) about
\(1,2,3,3.987\) check strict alternating derivative signs.
On their complement check strict alternating pressure signs.
All margins are greater than .0001 before the two errors.
The code subdivides and compares the constant coefficient
with the absolute sum of the other coefficients after
mapping each subinterval to \([-1,1]\).

The unnormalized lower bounds for the pressure off the
intervals and its \(E\) derivative within them exceed
\(10^{-400}\), using \(v\ge6a_*>10^{-21}\)
and \(d/dE=-(2v)^{-1}d/dv\). This transfers both exclusions
and uniqueness to the actual return by the exterior estimate.

## From \(t=.026\) to \(v=.0021\)

The derivative test \(S(j)=I'(h)\) is enclosed by
[middle.py](middle.py). We use the following rational windows
around its possible sign changes.

| Center \(c\) in \(j\) | Bound \(b\) |
|---:|---:|
| −2299.9409 | .3 |
| −1532.4596 | .2 |
| −261.1883 | \(2\cdot10^{-7}\) |
| −71.8109 | \(10^{-9}\) |
| −27.9756 | \(7\cdot10^{-11}\) |
| −12.4886 | \(10^{-11}\) |
| −5.67565 | \(3\cdot10^{-12}\) |
| −2.0050 | \(4\cdot10^{-13}\) |
| 3.1375 | \(10^{-17}\) |
| 7.9895 | \(3\cdot10^{-22}\) |

Use radius .004 at every center. The program checks
\(|S|<b\) inside each window and strict alternating signs
with \(|S|>10^{-90}\) on the complementary intervals,
starting positive. On \([c-.1,c-.05]\) it checks the
stronger bound \(|S|>b\) with the sign preceding the window.
The continuation and numerical bounds are given below.

By (1) the function \(Y=e^jD\) is strictly monotone on each
complementary interval. It is positive initially and has
the same strict sign as \(S\) at each \(c-.1\).
For the first window this follows from the initial sign.
For each later one, the preceding monotonic interval has
a zero before \(c-.1\), by the known nine brackets of
Paper75. Their order with respect to these windows is
checked by [anchors.py](anchors.py).
Now the growth of \(|Y|\) through the preceding .05 segment
is at least \(.05 e^{c-.1}(b-2\delta)\), strictly larger
than the total possible loss \(.008 e^{c+.004}(b+2\delta)\)
inside the window. Hence there are no zeros in the windows.
The first monotonic interval starts positive and increasing.
The last is increasing and ends negative by the sign at
\(v=.0021\). Thus only the nine intervening monotonic
intervals can have zeros, at most one each.

## Continuation of the derivative integral

The folded contour moves through the axes in the central range.
For a complex disk of energies we need a representation that
continues without a jump when an endpoint crosses an axis.
The disk checks in [disks.py](disks.py) use the following formula.

Let \(a<b\) be the wall roots, \(\Delta=q-p\) and
\(z(x)=Q(x,-d)\). On the oval, using \(z\) as a variable,

\[
 R_U(z)=\Delta U^2=q(A-z)+h/z^m,\qquad
 R_W(z)=\Delta W^2=p(z-L_0)-h/z^m .
\]

Write \(r_U,r_W\) for the respective zeros of the two
radicands, which are the upper and lower turns of \(z\).
In both cases \(h=d(r-c)r^m\) with \((d,c)=(q,A),(p,L_0)\)
respectively. Here \(d\) is a temporary parameter, distinct
from the cut offset. Write \(D_U=-q,D_W=p\).
For \(i=U,W\) put

\[
 \Phi_i(z)=\frac{R_i(z)}{D_i(z-r_i)}
 =1+\frac{m}{|D_i|}\int_0^1
            \frac{h}{[r_i+s(z-r_i)]^{m+1}}\,ds .
\tag{2}
\]

It is analytic at the turn. For \(X=U,W\) let \(E_X\)
denote \(E_2,E_1\) respectively (the polynomials of
[lowcheck](../../Paper75/arxiv/lowcheck.tex)). At each
contact \(x=a,b\) use the signed primitive

\[
 J_X(x)=\frac{X(x,-d)}{D_X}
   \int_0^1\frac{E_X(\xi)}
   {\xi^2\sqrt{\Phi_X(z(x))}\sqrt{\Phi_X(\xi)}}\,ds,
 \qquad \xi=r_X+s^2(z(x)-r_X).
\tag{3}
\]

Indeed on either real branch this is the integral from
\(r_X\) to \(z(x)\) of \(E_X(z)\,dz/(2\Delta z^2 X)\).
Substitute \(\xi\) as above and use
\(D_X(z(x)-r_X)\Phi_X(z(x))=\Delta X(x,-d)^2\).
The primitive is continuous through the turn on the
real oval. The derivative formula of
[low_slope](../../Paper75/arxiv/low_slope.tex) now gives

\[
             S(j)=[G/Q-H_w+J_U+J_W]_{a}^{b}.
\tag{4}
\]

For real node values [prime.py](prime.py) uses the same
formula with the common integration ranges canceled.
It brackets the wall and turn roots and integrates by
Acb, using the ordinary and turn formulas of
[late_slope](../../Paper75/arxiv/late_slope.tex).
For a turn satisfying \((t/c)^m<10^{-61}\) use
\(r=c+[-10^{-60},10^{-60}]\), since
\(0<r-c\le(t/c)^m/d\). For wall contacts close to
\(K=0\), the paper's close routine supplies their
enclosures and the logarithms of their distances.
Every omitted or canceled range is determined by
strict branch sign tests. The quantities retained
for interpolation include the full quadrature
uncertainties.

### Enclosing the moving roots

On a trial disk \(|j-j_0|\le R\), let \(H=\log h(j_0)\).
The real center root \(x\) is first enclosed by bisection
or the close bounds. For regular inversion the logarithm
of the defining product at \(x+w\) changes by
\(\sum b_i\log(1+w/u_i)\), with positive exponents \(b_i\).
For the turns the list of \((b_i,u_i)\) is
\((m,r),(1,r-c)\). For the contacts use distances to
the two wall roots of \(Q\) with exponent \(m\), and to
both roots of \(K\) with exponent 1. Use signed distances
\(u_i=x-\text{root}_i\). Let \(s_0=|\sum b_i/u_i|\).
For one of the factors \(k=1.1,1.25,1.5,1.9\) take
\(l=kR/s_0\). Require

\[
     l<\min |u_i|,\qquad
     \sum_i\frac{b_i l^2}{2|u_i|(|u_i|-l)} < (k-1)R .
\]

The latter bounds the log remainders at \(|w|=l\).
Rouché against the linear term gives one simple
continued root within distance \(l\) of the center
root, analytic throughout the disk.

For roots very close to a zero of the defining product,
use that zero as center. At a turn choose
\(l=2\exp(H-m\log c+R)/d\) and require \(l<10^{-5}c\).
On the circle the product \(d(z-c)z^m\) has modulus
at least \(dl c^m(1-l/c)^m>\exp(H+R)\).
At a wall root \(x_0=x_m,x_p\) of \(K\) put
\(y=Q(x_0)\) and \(l=2\exp(H-m\log y+R)/|K'(x_0)|\).
Require \(l<10^{-5}\) and, with \(x_1\) the other root,

\[
 \left(1-\frac{l}{|x_1-x_0|}\right)
 \left(1-\frac{l(2|x_0|+l)}{y}\right)^m>1/2 .
\]

Again the modulus exceeds \(\exp(H+R)\) on the circle.
Each of these disks isolates the desired real branch
at its center by strict monotonicity of the defining
product near the indicated zero. In particular on
the real side the root lies between that zero and
the point at distance \(l\) towards the positive
levels. The small-root tests in the code also compare
with the original real centers as a consistency check.

From these estimates form entries \((z,dz,k,dk)\)
meaning that the moving value of \(Q\) is within
\(dz\) of \(z\), and \(h/Q^m\) within \(dk\) of \(k\).
At a contact use the quadratic polynomials \(Q,K\)
of the wall abscissa for both bounds. At a turn
use the affine function \(d(r-c)\) for \(k\).
The checks require the moving \(Q\) values to have
real part above .02, modulus below 2 and \(dz/z<.3\).

### Excluding complex radical zeros

Take each of the four segments in (3), with
\((z,dz,k,dk)\) the entry corresponding to the lower
real end and \((y,dy,b,db)\) that for the higher end.
Thus on the \(W\) segment the turn comes first, and
on the \(U\) segment the contact comes first. Use
hats for actual moving quantities. Put \(t_0=y/z-1\).
An absolute bound \(l\) on
\(|\hat y/\hat z-1-t_0|\) is

\[
         l=(dy+(1+t_0)dz)/(z-dz).
\]

When \(k>dk,\ b>db\) both centers are the actual
real center values. Then also use, if smaller,

\[
 l=(1+t_0)\{\exp[-\log((1-dk/k)(1-db/b))/m]-1\}.
\]

This follows by continuing
\((\hat y/\hat z)^m=\hat k/\hat b\) from the real
center and bounding both log changes. Write \(a=t_0-l\),
requiring \(a>-.1\). At the point \(\xi=\hat z(1+u(\hat y/\hat z-1))\)
of the segment, with \(0\le u\le1\), we have

\[
 \frac{m h}{d\,\xi^{m+1}}
  =\frac{m\hat k}{d\,\hat z}
    (1+u(\hat y/\hat z-1))^{-m-1},
    \qquad d=|D_X|.
\]

Its modulus is at most \(b_0(1+u a)^{-m-1}\) for
\(b_0=m(k+dk)/((z-dz)d)\). If this is below .5
throughout, the segment passes. Otherwise require
\(k>dk\). The absolute phase, before reduction
modulo \(2\pi\), is at most

\[
     \arcsin(dk/k)+\arcsin(dz/z)+(m+1)ul/(1+ua).
\]

Check that this bound is below 1.57 through \(u=1\),
or, for \(a>0\), to the point where the modulus
bound falls to .45, whichever comes first. This
proves that the real part is above \(-.5\) on
the segment. Consequently (2) gives
\(\Re\Phi_X>.5\) along the entire segment, including
at the turn. The square roots in (3) are holomorphic
principal roots throughout the \(j\) disk.

### Size of the continuation

Each primitive (3) has modulus below \(10^{10}\),
using \(|X|<2,\ |D_X|>1,\ |\xi|>.02\) and
\(|E_X(\xi)|<4\cdot10^4\). For the boundary terms
use the paper's partial fractions for \(F_{\rm cut}\)
in [contours.py](../../Paper75/arxiv/anc/contours.py).
Each contact has modulus below .95 and distance
above .05 to the root of \(K\) on the other side.
The two roots of \(Q\) have modulus above .96.
All logarithms of these distances, continued from
the real-centered logs of positive magnitudes, have
modulus below 10. For the potentially close root
\(x_0\) of \(K\), use

\[
 \log|x-x_0|=\log h-m\log Q(x)
            -\log|[x^2]K|-\log|x-x_1|
\]

on the real branch and continue analytically.
Its modulus stays below \(10^5\), using \(j_0>-2700\),
\(j_0<14,\ R\le512,\ |\log h-j|<100\).
The reciprocal poles of \(F_{\rm cut}\) occur only at
the two zeros of \(Q\). The coefficient checks in
anchors.py now bound the absolute value of (4) by
\(10^{15}\) on the whole disk.

## Interpolation and coverage

Start at \(j_0\) corresponding to \(t=.026\).
Each accepted disk is used for the interval
\([j_0,j_0+.6R]\), shortening the final interval
to the endpoint \(v=.0021\). The next center equals
the preceding endpoint. Each exact runtime choice
of radius is \(512(3/4)^k\) for a nonnegative integer
\(k\), with all checks done using Arb. Map each
interval to \([-1,1]\). Its Bernstein ellipse
of parameter 4 lies inside the verified disk,
since \(.3(1+(4+1/4)/2)<1\).

Interpolate \(S\) at the \(N+1\) extrema of \(T_N\),
using the even discrete Fourier transform and
ordinary Chebyshev polynomials. The exact Chebyshev
coefficients at degree \(k>0\) are bounded by
\(2\cdot10^{15}4^{-k}\), by Cauchy's inequality in
the variable \(u\) with \(x=(u+u^{-1})/2\).
On these nodes each higher term aliases a single
polynomial of degree at most \(N\), of the same
supremum bound one on \([-1,1]\). The program allows
\(10^{16}4^{-N}\) for the total tail and alias error.
It adds the radii of every computed coefficient and
the absolute sizes of any dropped terms. The
polynomial of the retained midpoints is computed
with ball arithmetic.

Intersect the interval with each relevant test
segment, rounding its endpoints outward in the
normalized coordinate. Subdivide as necessary,
translate and scale the polynomial to \([-1,1]\),
and bound the variation about its constant term
by the absolute sum of the remaining coefficients.
Including the error above proves each requested
inequality on the entire covered interval.
