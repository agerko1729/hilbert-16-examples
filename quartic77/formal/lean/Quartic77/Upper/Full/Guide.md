# Full central ovals

[Complete.lean](Complete.lean) assembles the upper bound. The conclusion of
`Whole77.High.complete` is membership in `Full77.Upper.found`. This set
consists of periodic images passing through one of twenty fixed points
on a transverse line. Its extended cardinality is exactly 20 by
`Full77.Upper.found_exact`. The separate lower bound proves hyperbolicity.

Write $T$ for the height at tangency, $G=10^{50000}$ and
$h=\log Q+\log K/2789-T$. For a periodic image with $K>0$,
it suffices to have $h\ge10^{-4000}$ at **one point**.
`Whole77.high_of_point` and `Whole77.high_of_energy` give the two
entry conditions. The latter uses the weighted energy
$\log Q+\log K/2789+\varepsilon\log|L|\ge T+2\cdot10^{-4000}$,
where $\varepsilon=G^{-2500}$.

## Twenty short returns

[ShortPhysical.lean](ShortPhysical.lean) captures every periodic image
through a level in $[10^{-46},10^{-23}]$. Strict radial
monotonicity gives its angular coordinate. The return construction,
extended to initial heights in $[10^{-47},10^{-22}]$, reaches the
point by continuity in the initial height. Both ends of that return
lie on the given image. Transversality and uniqueness of intersection
with the line force the initial height to be a fixed point.

The twenty brackets in $x=\sqrt{10^{32}h}$ have endpoints
$(100i\pm6)/2100$, $i=1,\ldots,20$.
[Mesh.lean](Mesh.lean) bounds the ordinary comparison polynomial
$A\prod_{i=1}^{20}(x-i/21)$, where $A>19\,000\,000$, between
the brackets on $[0,1]$. On each interval $42x\in[j,j+1]$,
the absolute value of the $i$-th factor outside the brackets is at least

$$
  \frac{\max(6,\ 50j-100i,\ 100i-50(j+1))}{2100}.
$$

The 43 integer checks, including the endpoint $x=1$, give the
strict gap $2\cdot10^{-10}+2\cdot10^{-6}x^{20}$.
[Short.lean](Short.lean) combines this gap with the normalized
period error and the slope bounds already proved in the twenty
brackets. Thus the fixed points in $[10^{-39},10^{-32}]$ are
precisely the twenty previously certified ones.

The nominal integral exceeds $10^{-330}$ on
$[10^{-5000},10^{-39}]$ and on $[10^{-32},10^{-22}]$.
Near tangency the pole is recentered at the exact contact.
Put $w=10^{32}h$ and use $j\in[-1,1]$ for the local angular
coordinate. The numerator error on the middle arc is
$O(\max(|j|,\sqrt{w})^3)$ near $(0,0)$. For $0<w\le1$
the density error on each arc is bounded by $10^{-360}/(|j|+w)$. Its integral gives a total error at most $10^{-350}$
for $w\ge10^{-5000}$. The second interval uses a period error at
most $2000w^{10}/10^{330}$ and a comparison curve greater than
$w^{10}/10^{322}$. See [Bound.lean](Bound.lean),
[Lower.lean](Lower.lean) and [Long.lean](Long.lean).

The longer interval uses the same 24 arithmetic probes at $w=0,\ldots,23$
as in the short-return proof. For a residual bounded in the coefficient
norm of radius $10^{28}$ by $10^{50}$, and by $10^{-610}$
at the probes, divided differences give the bound

$$
     (3z)^{24}10^{-610}+(2z/10^{28})^{24}10^{50},
     \qquad z=10^5\sqrt w .
$$

It holds up to $w$ for $1\le w\le10^{10}$, by
[Extend.lean](Extend.lean). After propagating the resulting error,
[Bridge.lean](Bridge.lean) uses a denominator at least
$w^2/10^{73}$. [Continue.lean](Continue.lean) checks the continued
comparison polynomial by shifting its argument by 1 and bounding
the successive Horner expressions from below.

## Arbitrary periodic images and the focus

[Separation.lean](Separation.lean) derives $h\ge10^{-4001}$ along
the image and bounds its height variation by $G^2\varepsilon$.
When the initial depth $-T-h$ is at least $G^{-1400}$, the
whole angular chart is regular along the image. To compare its
motion with the nominal integral, subtract the periodic primitive
of the frozen nominal density minus its mean. The resulting
corrected height takes equal values at the ends of the period.
Rolle's theorem and the nonzero angular velocity give a point where
the mean equals the difference between the frozen and actual
densities. Bounds from [PairedVelocity.lean](PairedVelocity.lean)
then give an absolute nominal integral at most $G^{-1419}$.
This argument in [Balance.lean](Balance.lean) works for an
arbitrary winding number.

At smaller depth the image lies in the square
$|U|,|W|\le\tau=G^{-680}$. Multiply the field's annihilating
one-form in these rotated coordinates by

$$
  \frac{1+\sigma P(U,W)}{LQK_*},\qquad
  P=z_1U+z_2W+z_0(U^2+W^2)+z_3U^3+z_4U^2W+z_5UW^2+z_6W^3 .
$$

Here the starting form $L\alpha$ has polynomial coefficients `NU` and `NW`
in [FocusForm.lean](FocusForm.lean). The rational choices in
[FocusData.lean](FocusData.lean) cancel all terms through weighted
order three in the curl except the constant multiple of
$\varepsilon$. More precisely, the curl equals

$$
  \frac{\sigma L}{(LQK_*)^2}
       (\varepsilon\,\mathrm{foc}+R),\qquad
  \mathrm{foc}<-10^{-10},\qquad |R|\le\varepsilon\,10^{-20}.
$$

The proof expands $U,W$ to weight one and $\varepsilon$ to
weight three, bounding the remainder by $G^{59}\tau^4$.
The $W$-velocity is strictly decreasing in $U$ across the
square. [Focus.lean](Focus.lean) applies the transverse nullcline
argument from `Quartic77.Upper.NullRule` to exclude periodic motion.

## Integral over the remaining levels

For $h>10^{-22}$ let $\ell$ be the unperturbed radius in the
contact direction relative to the tangent radius, and set
$r=1-\ell^2$. [Family.lean](Family.lean) gives

$$
   h\le r\le20h,\qquad r<1,\qquad \ell^2\ge -T-h .
$$

Use the rational angle $t\in[-1,1]$ and pair antipodal points.
The normalized radius and the angular correction are respectively
$m=\lambda(t,h)/\ell$ and $g=A(t,h)/\ell$.
Their reference conditions are $m(0)=1,\ g(1)=-g(-1)$.
The separation bound $d^2-y(t,h)^2\ge r/100$ controls the
distance from the cut.

Subtract $b\,\partial_t\log(d^2-y^2)$ from the paired nominal
density and divide by $\ell^2$. Then subtract a pole pair with
residue $\sqrt r\,V$ and integral $\pi\sqrt r\,V$.
The logarithmic derivative integrates to zero. The four scalar
parameters $b,\rho,\beta,V$ depend on $r$ alone.
[BroadPole.lean](BroadPole.lean) gives the two pole denominators

$$
   (t-\beta)^2+r\rho^2,\qquad (1+\beta t)^2+r\rho^2t^2 .
$$

Within each band, each panel supplies candidate polynomials in the two rescaled variables for
$m,g$ and for a primitive $Z$ of this regularized density.
The two values of each function at a shared endpoint coincide exactly.
The reference conditions at 0 and at the two ends also hold exactly.
Three polynomial residuals encode the radial equation, the derivative
of the angular correction and the proposed derivative of $Z$.
[GridTrace.lean](GridTrace.lean) transfers each of the three
residual bounds $\delta=r^{12}/10^{50}$ to the physical angle.

For a proposed radius $v$ the additional shape requirement is
$|(1+t^2)v-1|\le1/100$. It implies $Q>0.91,\ K>0.07$
and gives a lower bound for the magnitude of the derivative of the normalized
height with respect to radius. Integrating the radial residual
from 0 gives $|v-m|\le\delta$ by
`Track.radius_fit` in [BroadTrace.lean](BroadTrace.lean).
The respective errors in the radial derivative, the angular
correction's derivative and the correction itself are at most
$10^9\delta,\ 3\cdot10^{16}\delta,\ 10^{17}\delta$.
At the true radius and correction the last residual is at most
$2\cdot10^{31}\delta$. Its denominator is at least $r^2/10^7$,
giving a pointwise error at most $r^{10}/10^{11}$.
The endpoint inequality

$$
   Z(1)-Z(-1)+\pi\sqrt r\,V\ \ge\ r^{10}/10^9
$$

therefore gives a nominal integral at least $\ell^2 r^{10}/10^{10}$
by [BroadEstimate.lean](BroadEstimate.lean). This exceeds $G^{-1419}$
at the depths left after the focus exclusion.

## Finite data

The numbers in the last column are angular endpoints in units of $1/128$.
Every adjoining pair gives one panel.

| Band | Range of $r$ | Panels | Endpoints |
|---|---|---:|---|
| 1 | $[10^{-22},1/32]$ | 9 | −128, −76, −50, −34, −20, −9, 9, 32, 68, 128 |
| 2 | $[1/32,1/16]$ | 11 | −128, −72, −40, −24, −12, −5, 5, 12, 26, 52, 86, 128 |
| 3 | $[1/16,1/8]$ | 10 | −128, −72, −40, −24, −13, −7, 7, 18, 37, 68, 128 |
| 4 | $[1/8,1/4]$ | 9 | −128, −68, −32, −14, −9, 9, 24, 52, 85, 128 |
| 5 | $[1/4,1/2]$ | 7 | −128, −64, −30, −12, 12, 34, 67, 128 |
| 6 | $[1/2,1]$ | 5 | −128, −62, −20, 20, 62, 128 |

The 51 panels give 153 bivariate polynomials. Their coefficients
are integer multiples of $2^{-2240}$. The first band uses $x=32r$.
It checks each residual on the complex disks $|x|\le2^{-69}$ and
$|x|\le1$. The maximum modulus principle on the intervening annulus
applied to the residual divided by $x^{12}$ gives the desired
relative bound. The other bands use $x=Dr-3$ with
$D=64,32,16,8,4$ and one unit disk each. There are
$3(2\cdot9+42)=180$ residual checks.

[GridEstimate.lean](GridEstimate.lean) interprets each integer
calculation as a uniform bound on a complex disk. [Bivariate.lean](Bivariate.lean)
and [Alias.lean](Alias.lean) pack the height exponents at stride $N$.
Whenever a coefficient of a product wraps around the stride,
its missing contribution is bounded by twice the product of
the weighted coefficient sums divided by $2^{WN}$.
Here the weight at exponent $i$ is $2^{W(i\bmod N)}$.
Rounding and propagation of the mass bounds are proved in
[GridProduct.lean](GridProduct.lean).

For the five larger bands $V=0$, and the endpoint inequality
is polynomial. For band 1 let $y=\sqrt{x}$. The inequalities
$2^{-35}\le y\le1$ and $\pi\sqrt r\le3y/4$ reduce the endpoint
check to two polynomial inequalities with respective additions
0 and $3yV/4$. [BroadSigns.lean](BroadSigns.lean) bounds a tail
starting at an even exponent by its negative absolute coefficient
sum times that power. After a projective substitution taking the
positive ray to the desired interval, all coefficients are
nonnegative. [BroadMoment.lean](BroadMoment.lean) converts these
seven sign checks to the lower bounds for the integral.

The table counts stored entries in the radius, correction and primitive
arrays, including any zeros within a row. The two degree columns
give upper bounds in the local rescaled variables. The tail exponent
is $2k$ in `Pos.cert` for the endpoint inequalities.

| Band | Height degree | Angular degree | Entries | Tail exponent |
|---|---:|---:|---:|---:|
| 1 | 109 | 666 | 316,959 | 28 |
| 2 | 187 | 236 | 268,434 | 8 |
| 3 | 179 | 222 | 259,651 | 6 |
| 4 | 171 | 187 | 252,454 | 6 |
| 5 | 163 | 176 | 226,563 | 6 |
| 6 | 155 | 166 | 197,877 | 4 |
| **Total** | | | **1,521,938** | |

The integer arrays describe proposed functions. The proof checks
their residuals and endpoint inequalities directly, independently
of how the coefficients were fitted.

## Reproducing the inputs

From the `quartic77` directory, run
`python verification/generate_full_upper.py --check --band 6` to
recompute one band using Python and `python-flint`. Omit `--band 6`
to check all six. The script compares the entire integer data blocks
including the common shifts, the choice of units for the low digits,
the four scalar polynomials and the matching endpoints. It reads
the chosen arithmetic layouts from the Lean files. This comparison
is optional and leaves the source files unchanged.

At each height the script uses angular power series with 600 decimal
digits of working precision. It solves for the radius by Newton
iteration and integrates the differentiated angular correction
from arc to arc. For band 1 it locates the near complex pole
and removes a quadratic factor locally before forming the primitive.
It interpolates the results in height and adjusts the constant
values to match exactly at each angular boundary. In band 1, 18
nodes very close to tangency supply the first 13 height coefficients,
and 160 farther nodes supply the rest. Bands 2 through 6 use
188, 180, 172, 164 and 156 nodes, respectively.

[ScaledRow.lean](ScaledRow.lean) and [GridStage.lean](GridStage.lean)
insert small low-order digits into the arc inputs to reduce collisions
of Lean's hashes for large integers. These adjustments preserve the
polynomials at angular coordinates $0,-1,1$ on every panel.
The adjusted polynomials undergo all the same kernel checks. Large
panels can check five intermediate arrays individually, including
the full packed integer in each array. `Run.fromStages` then
combines these equalities with the checks of the products.
