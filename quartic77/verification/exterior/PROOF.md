# Counting exterior returns

For the field with $m=2789$, the four families of regular exterior returns have respective counts $1,8,3,3$. The [exterior lower bound](../../formal/lean/Quartic77/Exterior/Fifteen.lean) supplies distinct periodic images in these families. The upper bound [Lower77.Box.Lower.regular](../../formal/lean/Quartic77/Upper/Exterior/LowerLaunch.lean) counts the union of the images of closed returns on the four launch intervals. Applying this bound to *all* exterior periodic images also requires the orbit classification in [Detect](../../formal/lean/Quartic77/Upper/Detect). In particular, small scalar periods alone do not place an orbit on a section.

## Heights and turns

In the region $Q=1-U^2-W^2>0,\ K=1-pU^2-qW^2<0$, write

$$
 F=\log Q+m^{-1}\log(-K),\qquad \delta=q-p,\quad A=1-1/q,\quad
 C=mA/(m+1),\quad B(z)=z^m(A-z).
$$

This is the nominal height. The actual energy also contains a wall term. On a nominal level put $z=Q,\ k=e^{mF}z^{-m}$. The unsigned coordinates are

$$
 u=\sqrt{(q(A-z)-k)/\delta},\qquad
 w=\sqrt{(1-p+pz+k)/\delta}.
$$

The two turns $a<C<b$ of a peak oval solve $B(z)=e^{mF}/q$. The wall is $y=-d$ in chart coordinates $(x,y)$. Write $Q(s),K(s)$ for the restrictions to $(s,-d)$. At either end of a divided contour the wall height $H(s)=\log Q(s)+m^{-1}\log(-K(s))$ equals $F$.

We use $E_1,E_2$ for the two quadratic pressure polynomials of the paper. Lean calls them $\mathrm H_1,\mathrm H_2$. In [PeakNominal](../../formal/lean/Quartic77/Exterior/PeakNominal.lean) the whole period is

$$
 P(F)=-2\int_a^b \frac{E_2(z)u}{z^2 k}\,dz .
$$

For a contact pair $l<r$, [Minor](../../formal/lean/Quartic77/Upper/Exterior/Minor.lean) defines a period $M(F,l,r)$ by combining the wall potential difference with the integral of $(E_2u-E_1w)/(z^2 k)$ between the ordered contact radii. On the lower peak the major period is $T=-P-M$. On the upper peak the exclusion test uses $P+M$. Below, the size threshold for peak periods is $\epsilon_0=10^{-50000}$.

## From a periodic orbit to a scalar inequality

[Detect.Trace](../../formal/lean/Quartic77/Upper/Detect/Trace.lean) shifts the time origin and records whether an orbit crosses $U=0$ and whether it passes through either active wall strip. Transversality and uniqueness of crossings with each orientation imply that each event occupies at most one time interval. On the arcs between them the orbit follows the nominal level closely. [Detect.Gauge](../../formal/lean/Quartic77/Upper/Detect/Gauge.lean) joins the arc and wall primitives continuously. Integrating the orbit identity around the loop, and projecting the three possible pairs of endpoints to their nominal locations, gives

$$
 |\chi_0 P+\chi_- M_-+\chi_+ M_+|\le \epsilon_0 .
$$

Here the three indicators are zero or one, and $M_\pm$ use the corresponding wall contacts. See [Detect.Scalar](../../formal/lean/Quartic77/Upper/Detect/Scalar.lean). For $-5.541\le F$ and $e^F\le0.04818$, [Detect.Middle](../../formal/lean/Quartic77/Upper/Detect/Middle.lean) rules out an empty subset geometrically. All one-term and two-term sums exceed one in absolute value. When both wall events occur, $e^F\le0.013$, where the same bound holds for the three-term sum. Above the transition $W$ has fixed sign, so at most one wall contributes. Without an axis encounter there must be a wall event of contact width at least $10^{-10000}$. With an axis encounter, the whole and major tests below leave only the known upper and lower brackets. [Detect.Capture](../../formal/lean/Quartic77/Upper/Detect/Capture.lean) combines this reasoning with the annular construction at low heights.

## Whole peak

Let $h=e^{mF}/q$, $c(z)=E_2(z)\sqrt{A-z}$ and $\kappa_h(v)=\sqrt{1-h/\max(h,v)}$. The scaled period is

$$
 I(h)=-\frac{e^{mF}}{2\sqrt{q/\delta}}P(F)
     =\int_0^A z^{m-2} c(z)\,\kappa_h(B(z))\,dz .
$$

[WholePair](../../formal/lean/Quartic77/Upper/Exterior/WholePair.lean) finds points $L<C<R$ with the same value $V$ of $B$ and the same positive value $\rho$ of $c(z)/(z(C-z))$. To see existence, set $R=A(1+\cdots+t^{m-1})/(1+\cdots+t^m)$, $L=tR$. These points have equal $B$. After clearing denominators the matching equation changes sign between $t=0$ and a point near $1$, using $E_2(0)>0,\ E_2(C)<0,\ E_2(A)<0$.

Subtract $\rho z(C-z)$ from $c(z)$. The period is unchanged since the term removed from the integrand is proportional to $B'(z)\kappa_h(B(z))$, and $B(0)=B(A)=0$. The adjusted density is nonnegative where $B\le V$ and nonpositive where $B\ge V$. This follows from the decreasing factors $E_2(z)/(C-z)$ and $\sqrt{A-z}/z$ on each side of $C$ wherever the first factor is nonnegative. For $0<h<j$,

$$
 \kappa_j(v)=\kappa_h(v)\kappa_{j-h}(v-h),\qquad
 I(j)\le \kappa_{j-h}(V-h)\,I(h).
$$

This comparison in [WholeKernel](../../formal/lean/Quartic77/Upper/Exterior/WholeKernel.lean) propagates the positive sign to all smaller heights. At larger heights the factor could be small. [WholeMargin](../../formal/lean/Quartic77/Upper/Exterior/WholeMargin.lean) then uses $C-\eta/10^9\le z\le C$ to bound the negative contribution when $j+\eta\le B(C)$. With $D=10^{-3000}$, it propagates $I(h)\le-D^2$ to $I(j)\le-\eta^2D^3$. Taking $\eta=D^6$ gives a margin $D^{15}>\epsilon_0$. Thus [trap_test](../../formal/lean/Quartic77/Upper/Exterior/WholeWindow.lean) confines $|P|\le\epsilon_0$ to the existing upper bracket, for $F\le0$ and the stated separation from the peak.

A separate geometric check rules out the reflected whole oval at this height. The wall point with $s=-0.124790$ has strictly greater nominal height. Its radius $Q$ lies between the two negative axis encounters of a candidate whole orbit. On the negative-$U$ part of that orbit, an intermediate value gives the same $Q$. With the negative wall inactive, the actual point has smaller $-K$ than the wall point. It therefore has larger $|U|$ and smaller $|W|$. Rotation back to $y=-eU+cW$ puts it above $y=-d$, contradicting its side of the wall. See [NegativeWhole](../../formal/lean/Quartic77/Upper/Exterior/NegativeWhole.lean).

## Small caps

On either wall interval put $\lambda=-K(s)/k(F,Q(s))=\exp(m(H(s)-F))$ and $g=K(s)+k(F,Q(s))$. Strong concavity gives $H(s)-F\ge(s-l)(r-s)$, hence $\lambda-1\ge(s-l)(r-s)$. In [MinorWeight](../../formal/lean/Quartic77/Upper/Exterior/MinorWeight.lean) the endpoint difference of a modified potential still equals $M$. Rationalizing both radical differences shows its derivative has the form $(\lambda-1)\,S(s)$.

On the positive wall $S\le-1$ for $F\ge-3.04$, so $M\le-(r-l)^3/6$. Near the negative wall maximum, add $(0.6775689+1.1s)g^2/(2k)$ to the potential. This vanishes at the two endpoints. The inequality

$$
 \frac1{x+y}\ \ge\ \frac1{2x}-\frac{y^2-x^2}{8x^3}\qquad (x>0,\ y\ge0)
$$

gives a bound affine in $g$ for the new factor multiplying $\lambda-1$. Two polynomial sign checks show that its constant term is at least $10^{-6}$ and the coefficient of $g\le0$ is nonpositive. Thus $M\ge10^{-6}(r-l)^3/6$ there. See [MinorTangent](../../formal/lean/Quartic77/Upper/Exterior/MinorTangent.lean), [MinorLocal](../../formal/lean/Quartic77/Upper/Exterior/MinorLocal.lean) and [UpperCap](../../formal/lean/Quartic77/Upper/Exterior/UpperCap.lean).

For $r-l\ge10^{-10000}$ these cubic bounds exceed $\epsilon_0$ in magnitude. On the rest of the lower launch interval the weighted derivative of $M$ is negative, so the positive lower bound at the high end propagates to lower heights. [PeakTests](../../formal/lean/Quartic77/Upper/Exterior/PeakTests.lean) combines the whole, major and minor tests for $F\ge-3.03284$. The complementary transition estimate [Low.Exclusion](../../formal/lean/Quartic77/Upper/Low/Exclusion.lean) controls sums of peak periods for $-5.541\le F,\ e^F\le0.04818$.

## Eight lower returns

Put $Z=Q(l),\ Y=Q(r)$, so $a<Z<Y<b$. Write

$$
 D_u=\frac{E_2(z)}{2\delta z^2 u},\qquad
 D_w=\frac{E_1(z)}{2\delta z^2 w}.
$$

Let $J(x,y)$ be the oriented integral of $D_u$ from a turn $x$ to an interior point $y$, written in $z=x+(y-x)t^2$ with the factor $t$ canceled. Let $L$ denote the wall contribution to the derivative. In [SlopeThree](../../formal/lean/Quartic77/Upper/Exterior/SlopeThree.lean) and [MinorFall](../../formal/lean/Quartic77/Upper/Exterior/MinorFall.lean) the endpoint terms combine to give

$$
 \begin{aligned}
 T+T'/m &= L+\int_Z^Y (D_w-D_u)\,dz-2J(a,Z)+2J(b,Y),\\
 M+M'/m &=-L-\int_Z^Y (D_w+D_u)\,dz .
 \end{aligned}
$$

These quantities are $(e^{mF}T)'/(m e^{mF})$ and $(e^{mF}M)'/(m e^{mF})$. The wall term is the integral from $l$ to $r$ of $N(s)/Q(s)^2+(s_l-s_r)/(x_+-s)$, where $N$ is a quartic and $s_l,s_r$ are the wall residues. Subtracting a multiple of the derivative of $H$ removes the pole near the lower contact without changing this integral.

The two derivatives are enclosed throughout 37 successive intervals of the left contact $l$. A second polynomial variable parametrizes each integration panel.

| Panel type | Panels | Polynomials | Of these, primitives |
| --- | ---: | ---: | ---: |
| From a turn to its contact | 74 | 222 | 74 |
| Between contact radii | 703 | 3,515 | 1,406 |
| Along the wall | 64 | 64 | 64 |
| Total | 841 | 3,801 | 1,544 |

The power $k$ is anchored at $-K(l)$ and propagated by bounding the residual $z\,dk+m k\,dz$. [SlopeFlow](../../formal/lean/Quartic77/Upper/Exterior/SlopeFlow.lean) uses absolute error along increasing radii and relative error on the arm where the radius decreases. The end residuals control the two turns and far contact. Near a turn, the equation for the difference of squares for the regularized root is differentiated, then integrated from the turn, where the defect vanishes. This preserves a factor of $t^2$ before division. The middle panels use direct quadratic radical residuals. For each primitive, multiplication by the positive denominator gives a polynomial residual for its derivative.

[Packed](../../formal/lean/Quartic77/Upper/Exterior/Packed.lean) bounds the sum of absolute residual coefficients using exact integer products and bit masks. [SlopeStack](../../formal/lean/Quartic77/Upper/Exterior/SlopeStack.lean) adds the errors. [SlopeResult](../../formal/lean/Quartic77/Upper/Exterior/SlopeResult.lean) includes the rounding of the final two univariate bounds. With $n_W$ wall panels, $n_M$ middle panels and precision index $o$, the combined error is at most $(5+2n_W+4n_M)2^{-o}$, rounded up to a power of two.

[SlopeRows](../../formal/lean/Quartic77/Upper/Exterior/SlopeRows.lean) checks 25 signed bounds by subdividing intervals and evaluating the univariate polynomials by Horner's rule. One bound makes the minor derivative negative throughout. Each of the eight major brackets uses three bounds. Orient the major period so the bracket is crossed from negative to positive. Its oriented weighted derivative exceeds $\epsilon_0$ up to a short interval $[c,d]$, is at least $2k_0$ on an earlier interval $[a,b]$ beyond the bracket, and is at least $-k_0$ on $[c,d]$. The last such short interval is a point. The checked inequalities

$$
 \epsilon_0\le k_0,\quad 6(d-c)\le b-a,\quad m(d-a)\le1
$$

ensure the gain on $[a,b]$ covers any subsequent loss, since $e^{md}\le3e^{ma}$. [SlopeRise](../../formal/lean/Quartic77/Upper/Exterior/SlopeRise.lean) applies this reasoning to the oriented period shifted by $\pm\epsilon_0$. Consequently $|T|\le\epsilon_0$ only in the eight original brackets. The return derivative estimates in those brackets give uniqueness of each actual closed return.

## Annuli and capture

The annular test $\mathcal R(F)$ has the same absolute value on both sides of the wall. [RingScale](../../formal/lean/Quartic77/Exterior/RingScale.lean) writes

$$
 e^F\mathcal R(F)=e^F L(F)+e^{2788(z_0-F)}+R(F).
$$

Here $z_0=\log A-30000\log(10)/2788$, $L(F)$ lies between $-1052000-185764F$ and $-1040000-185764F$, and $R(F)$ lies between $-0.052$ and $-0.020$ when $e^F\le10^{-7}$. Separate bounds cover larger $e^F$. In $-30<F<-5.54$, [RingGap](../../formal/lean/Quartic77/Upper/Exterior/RingGap.lean) gives successive signs $+,-,+,-$ with absolute value greater than one between and outside the three brackets

$$
 (z_0,z_0+3\log(10)/2788),\quad
 (\log 10^{-9},\log(5\cdot10^{-8})),\quad
 (\log 0.003,\log 0.0039).
$$

At a fixed point of the return map the absolute test value is at most one. Each bracket already has a unique closed return on each side.

[AnnularCapture](../../formal/lean/Quartic77/Upper/Exterior/AnnularCapture.lean) treats any tracked exterior orbit with $F\le-5.541$. It uses directions from $(0,-d)$ to place an orbit point on a traversal. Varying the launch height continuously gives the required energy at that angle. Section uniqueness then identifies the two ends of the traversal. For a peak, [RayCapture](../../formal/lean/Quartic77/Upper/Exterior/RayCapture.lean) uses the outer $U=0$ encounter and a widened height bracket to recover the section parameter. In both cases uniqueness for the differential equation identifies the closed traversal with the periodic image.

## Reproducing the arithmetic

The [optional generator](README.md) rebuilds all 37 derivative tables and their common sign tests. Run `python -B regenerate.py --check` from this directory to compare the complete sources and 19 fixed field coefficients. The separate [peak endpoint generator](../late/README.md) reproduces the upper bracket and five of the eight lower brackets. The remaining three pairs of endpoints are proved in [Early](../../formal/lean/Quartic77/Early). The interpolation routines only supply proposed coefficients. Lean checks residuals, signs, and all interval coverage from the integer data.
