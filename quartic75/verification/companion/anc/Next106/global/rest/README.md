# Period margins for the annulus and the two exterior disks

Use the fixed data of [Paper75](../../../Paper75/arxiv/field.tex) and
the proofs in [After75/negative](../../../After75/negative/RESULTS.txt).
Throughout \(Q>0,\ K<0\). Write \(H=|h|,\ F=\log(H)/m,\ t=e^F\),
\(A=1-1/q,\ L_0=1-1/p,\ j=\log(mH/(qA^{m+1}))\).
The signs below are for the counterclockwise test

\[
                      P=I/H=-\oint\psi .
\]

Let \(0<\rho\le10^{-40}\). Outside the smaller zero boxes specified
below, the following regular contours have

\[
                         |P|>10^{-100}\rho^2 .
\]

* Both annular sides at all positive \(H\) below saddle.
* Both divided minor caps when their deficit in \(F\) from wall
  contact is at least \(\rho\).
* The divided upper major throughout, and the divided lower major
  for \(t\le .112\) or \(j\ge-1.29522955479054396\).
* Both full ovals when their deficit in \(F\) from the peak is at
  least \(\rho\).

For \(\rho=10^{-10000}\) the margin is \(10^{-20100}\).
The other lower major levels require a separate argument. This
note supplies limiting estimates, a local sign of the perturbed
density and uniqueness on return sections. It does not classify
all periodic trajectories.

Run `python -I -B checkrest.py` in this folder with python-flint.
The program repeats the reference enclosure and the relevant
uniform checks from After75 and verifies the new bounds below.
The option `--reuse-reference` assumes the reference enclosure.

## Annular intervals

The original boxes in \(t\) are

\[
 [1.469,1.472]10^{-22},\qquad [5,10]10^{-6},\qquad
 [.0022,.0029].
\]

Move each endpoint inward by \(10^{-4}\) times its box width.
On the smaller endpoints \(|P|>1\) with opposite signs. On each
original interval \(|dP/dF|>1000\), with constant sign. Each smaller
interval lies more than \(10^{-30}\) in \(F\) from the original
endpoints. Both sides have the same bounds by negation.

In Section 5 of After75/negative, the upper \(P\) is decreasing,
increasing and decreasing on the three intervals
\((0,1.472\,10^{-22}]\), \([1.5\,10^{-22},2\,10^{-5}]\) and
\([.0001,L_0/2]\) respectively. These contain the original boxes.
In the two gaps it is below \(-10^{20}\) and above \(8000\),
respectively. From \(L_0/2\) to saddle the upper \(P<-8000\)
by Section 4. Hence \(|P|>1\) everywhere outside the smaller boxes.

## Collapsing contours

Write \(n=[d\psi]_{dU\wedge dW}\) and \(N=Q^2K^2 n\), as in
Section 2 of After75/negative. The following signs hold throughout
closed squares of half-width \(4\,10^{-15}\) in \(U,W\) about the
indicated points. The numerical values in the table are rounded
center values.

| Point | \(n\) | Minor or full oval |
|---|---:|---|
| Right wall maximum | \(-1.181\,10^9\) | \(W>0,L<0\) |
| Left wall maximum | \(-.001511\) | \(W<0,L>0\) |
| Positive \(W\) peak | \(-.0001606\) | \(W>0\) |
| Negative \(W\) peak | \(+.0001606\) | \(W<0\) |

On all four squares \(|N|>10^{-8},\ |n|>10^{-5},\ Q>.1,\
-K>10^{-4},\ |\nabla f|<100\). At the two wall squares the
derivative into the minor side is less than \(-.01\). The wall
restriction \(f_w\) has \(f_w''\le-2\), by factoring the wall
quadratics and using \(Q\le1\). At both peak squares
\(\nabla^2 f<-{\rm Id}\) by diagonal dominance, and \(|L|>.001\).

Take a respective deficit \(0<s\le10^{-40}\) in \(F\).
The cap or full disk at this level is confined to the square
of half-width \(10^{-15}\) in the wall or principal coordinates
respectively. Indeed, on the minor side inside the wall square,
\(f\le f_{\rm contact}-(x-x_{\rm contact})^2-.01|L|\).
At a peak \(f\le f_{\rm peak}-|w-w_{\rm peak}|^2/2\).
These inequalities exclude the exit edges of the small squares.
The regions are connected and contain their respective maxima in
their closures, by the two-disk and transverse wall geometry in
[exteriorquant](../../../Paper75/arxiv/exteriorquant.tex).
Each contains a square of side \(s/1000\) with one corner at
the maximum, on the allowed side, by the gradient bound.
Stokes therefore gives \(|P|>10^{-11}s^2\) at this deficit.

The smooth form \(\Theta\) in Paper75 has the same curl signs
with magnitude \(>10^{-6}\) throughout the four original squares.
Indeed replace \(\epsilon\) by complex \(\lambda\) and put
\(K_\lambda=K+\lambda K_1,\ \sigma=\lambda\gamma\).
For spatial complex polydisks of radius \(10^{-8}\) about these
squares and \(|\lambda|\le10^{-24}\), the variation of \(Q,K\)
is below \(10^{-6}\), and \(|\lambda K_1|<10^{-7}\).
Thus \(|Q|>.09,\ |K_\lambda|>9\,10^{-5}\) and
\(|QK_\lambda-\lambda\gamma T|>10^{-6}\).
The coefficients of

\[
 \Theta_\lambda=
 \frac{\omega+\lambda\omega_1+\lambda b\,dx
       -T(dQ/Q+\nu\,dK_\lambda/K_\lambda)}
      {QK_\lambda-\lambda\gamma T}
\]

are holomorphic and below \(10^{20}\) in modulus by the polynomial
bounds of [clearance](../../../After75/escape/clearance.tex).
Cauchy's estimate for one spatial and one parameter derivative
on half disks bounds the change of curl by \(10^{55}\epsilon\).
In particular the sign extends across the wall for this form.

## Full ovals and major caps

Let \(D(H)\) denote the full **lower** \(I\), including its auxiliary
continuation while the wall still cuts the oval. The full upper
\(I=-D\). The original full zero box has center
\(j_*=-1.29522955479054395\) and radius \(10^{-17}\) in \(j\).
Only the upper full oval is a contour of the cut family here.
Use radius \(9\,10^{-18}\) for the smaller box. Write \(H_l,H_r\)
for the smaller endpoints. There \(10^{-25}<|D/H|<10^{-23}\),
positive on the left, negative on the right. Moreover

\[
 6\,10^{-8}<I'_{\rm lower\ full}(h)<7\,10^{-8}
\]

throughout the original box, with derivative in signed \(h\).
The equation \((D/H)'_j=-I'(h)-D/H\) and integration from the left
smaller endpoint give \(|D/H|<2\,10^{-23}\) throughout this box.
Consequently \(|(D/H)'_F|>10^{-5}\) there. As for the annular boxes,
the clearance in \(F\) from the smaller to the original endpoints
exceeds \(10^{-30}\). The original boxes meet the height and
separation hypotheses of exteriorquant at \(\delta=10^{-40000}\),
and \(\epsilon<\delta^{1000}\). Its \(C^1\) comparison gives strict
monotonicity for the actual normalized return on each original
box and existence and uniqueness on the smaller box. In particular
an offset of \(10^{-3000000}\) in \(F\) from a smaller box stays
inside the monotonicity interval.

Here is a quantitative version of Section 1 of After75/negative.
Put \(B(z)=q(A-z)z^m,\ M=\max B\). In the integral for \(D\),
push the signed measure forward by \(v=B(z)\) before splitting
it into positive and negative parts. Write \(D=D_+-D_-\) where
each part integrates its nonnegative measure against
\(\sqrt{(v-H)_+}\). Both are nonincreasing, \(D_->0\) for \(H<M\),
and \(D_+/D_-\) is nonincreasing. Indeed the positive density
lies below the unique sign switch, the negative density above.
When \(H\) increases the new kernel divided by the old one is
nondecreasing in \(v\) on the old support. If the new height
passes the switch then \(D_+=0\).

Thus \(D(H)/H\ge D(H_l)/H_l>10^{-25}\) for \(H\le H_l\).
Set \(H_\rho=M e^{-m\rho}\). For \(H_r\le H\le H_\rho\),

\[
 \frac{-D(H)}H\ \ge\
 \frac{|D(H_r)|}{D_-(H_r)}\,\frac{|D(H_\rho)|}{H_\rho}
       >10^{-100}\rho^2 .
\]

Indeed \(H_r>10^{-40}\) and \(D_-(H_r)<1000\) by integrating
the absolute untransformed weight times the radical
(\(|E_2|<30,\ 0<z<A<1,\ B<13\)). The last factor has the
local peak bound just proved. Both wall maxima are more
than \(10^{-4}\) below the peak in \(F\).

At the right contact, \(j<-2\), so the same positive-side
comparison with \(j=-2\) gives full upper \(P<-2\,10^{-7}\).
At the left contact direct integration gives full lower
\(P<-2\,10^{-10}\). The upper divided major is the full upper
minus a positive minor, so it is below \(-2\,10^{-7}\) throughout.
The lower divided major is below \(-9.9\,10^7\) for \(t\le.112\)
by Section 4. On the entire original full zero box direct interval
evaluation gives lower divided major \(P<-5\,10^{-11}\).
From \(H_r\) through the left contact the lower major is at most
the full lower, which has the negative bound above even with
\(\rho=10^{-40}\). These bounds include the region of overlap
with the separate lower-major estimates.

## Minor caps and saddle limits

For the right minor with \(t\ge .05\), \(n<0\) throughout
by Section 2. At any deficit at least \(\rho\) the region
contains the small cap at deficit \(\rho\), so \(P>10^{-11}\rho^2\).
At \(t<.05\) the patch calculation there gives

\[
  P\ \ge\ \frac{.09^m/12000-10^4 .04^m/.02^2}{H}>1.
\]

For the left minor use \(I'(h)>0\) at \(j\ge-35\), proved in
Section 3. Both \(I\) and \(I/H\) increase as \(H\) decreases
from contact through this range. Hence the same small-cap bound
applies. Below \(j=-35\), \(I'(h)>-10^6\) and \(P(-35)>10^8\)
in the \(j\) coordinate, so \(P>9.9\,10^7\).

In the saddle limit Stokes gives the following bounds. Values
are for \(P=-\int d\psi\) on the indicated regions.

| Wall side | \(W<0\) lobe | \(W>0\) lobe | Sum |
|---|---:|---:|---:|
| Lower | \(\le-9.9\,10^7\) | \(\ge9.9\,10^7\) | \(\ge8000\) |
| Upper | \(\ge9.9\,10^7\) | \(\le-9.9\,10^7\) | \(\le-8000\) |

Indeed the left column follows from the major and minor bounds,
and the sums from the annular limits. The regions on each wall
side partition by the sign of \(W\) up to sets of area zero.

For precision, the table changes by less than one in each entry
if the two lobe levels are varied independently within
\(10^{-10000}\) of the saddle in \(F\), retaining the fixed
half-plane restrictions. Below saddle these pieces have artificial
edges on \(W=0\). To see continuity with a margin, at fixed \(z=Q\)
the superlevel inequality for \(k=-K\) is \(k\ge e^{mF}/z^m\), and

\[
 k=p(1-z)-1+(q-p)(1-z)\sin^2\theta .
\]

Between two levels differing by \(u\le10^{-40}\) the affected
range in \(k\) has width at most \(13(e^{mu}-1)<21000u\).
Since \(1-z\ge1/q\) there, the affected range of \(\sin^2\theta\)
has width \(<50000u\). Its inverse image in one turn has length
at most \(2\pi\sqrt{50000u}\), by
\(\sin^2 b-\sin^2 a=\sin(b-a)\sin(b+a)\ge\sin^2(b-a)\)
on a quadrant. With area element \(dz\,d\theta/2\) the area
is below \(10^4\sqrt u\). Near this saddle \(Q>.02\) and
\(k>10^{-1201}\) by the height bounds. The explicit numerator
in peaks.py gives \(|N|<10^7\) on the unit disk by absolute
coefficient bounds. Thus the change in either area integral
is below \(10^{2420}\sqrt u\). The same estimate applies at
either wall contact and to differences of superlevel sets
restricted by any fixed measurable subset.
