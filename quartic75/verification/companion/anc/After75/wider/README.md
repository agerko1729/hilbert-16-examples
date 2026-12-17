# The rest of the ordinary central family

For the rational coefficients in [Paper75](../../Paper75/arxiv/main.tex),
the limiting function \(M\) has **exactly 16** zeros on the full regular central
ovals, all simple. There is no further bracket on this family for the same
limiting test. The sign after the last bracket is negative through the
center endpoint, where the function tends to zero. The assertion concerns
the second variation \(M\). It is not an upper bound on the number of
cycles of the quartic, or on zeros for different parameters.
See [the extension to the quartic](RETURN.md) for a disk with exactly
16 cycles of the actual field.

Use Python with python-flint. First check the input and the inequalities in
Paper75 by running the following from this folder.

    python -I -B ../../Paper75/arxiv/anc/check.py --inner
    python -I -B checkwide.py

The first command is the original certificate. The second checks angular
strips, nine probes and a uniform interpolation bound. To run just its
strips and probes, add --smoke. The omitted file screen.py was an optional
double-precision experiment. Its results at small offsets are dominated
by rounding errors and are excluded from the certificate.

## A more economical angular integral

Write \(F=-f_\tau,\ u=\sqrt{s},\ u_c=\sqrt F,\ h(u)=M(u^2)/(2\pi)\).
Let \(a=a_*\) be the ordinary scale in Paper75. Use the
[angular coordinates of that paper](../../Paper75/arxiv/inner.tex), with
\(J=p+(q-p)\sin^2\theta,\ z=U^2+W^2,\ Z=K+\nu QJ\).
Use \(v\) for the coefficient called \(u\) in \(\mu=n\,d\theta+u\,df\)
there. Define \(k=v_\theta-n_f\) and let \(j\) be the zero-mean
angular primitive of \(k\). Since both \(n\) and
\(\ell=L_\theta/L\) have zero mean on the real ordinary ovals, \(j\)
can replace \(u_*\) in both products without changing their means.

Put \(a_i=A_{1,i}, b_i=A_{2,i}, B_0=Q(a_2W-b_2U)\).
Pull back \(d\mu=d(\omega/(QK))\) to \((\theta,f)\).
The determinant in the pullback of \(dU\wedge dW\) is
\(-z_f/2=QK/(2Z)\). Differentiating the polynomial numerators gives

\[
k=\frac{1}{Z}\left[
\frac{Ua_0+Wb_0+2G(q-p)UW}{Q}
-\frac32 Q(a_2U+b_2W)
+\frac{pUA_1+qWA_2+(p-q)UW B_0}{K}\right].
\]

The fifth and sixth unit columns simplify to means of

\[
 -(1-\nu)\frac{UW_\theta}{QK(K+\nu pQ)},\qquad
 (1-\nu)\frac{WU_\theta}{QK(K+\nu qQ)}.
\]

Indeed substitute the centered identity for \(dQ\) into the formula
with \(E=m-1\) in [regular.tex](../../Paper75/arxiv/regular.tex).
Write \(E_0\) for the sum of all six ordinary integrands with the
given weights. Then

\[
 h=\langle E_0+\ell\tau+(\gamma n-\ell)j\rangle,
 \qquad \tau=T/(QK).
\]

These formulas avoid any inverse radius. In particular
\(z_\theta/(2z)=-\nu QJ_\theta/(2Z)\) has a finite limit at the center.

## Analytic continuation in the level

Consider the closed Bernstein ellipse of parameter \(1.3\) for
\([0,u_c]\). The code checks that \(|1-\exp(f)|<.069\) there, where
\(f=-F+u^2\), and that each point has either
\(|u|<.034\) or \(\Re(u^2)>.0001\).
Checking the boundary suffices by the maximum principle for the first
bound. For the alternative, at fixed real part increasing the absolute
imaginary part makes both bounds harder to satisfy. On the boundary
\(|u|>.004,\ |F-u^2|>.001\).

In two complex angular strips we solve

\[
 z=\Phi(z)=1-\exp(f-\nu\log(1-Jz))
\]

by contraction, using principal logs. In the small family \(|u|\le.034\)
use \(|\Im\theta|\le .26,\ |z-.0665|\le.005\).
Here \(\Re K>.047,\ |\log K+1.25|<2.55\).
The bound in domain() with anchor \(\exp(-F+1.25\nu)\)
shows that \(\Phi\) maps this disk inside itself. Since
\(|\Phi'|=|(1-\Phi)\nu J/K|<.4\), we have \(|z_f|<1.67\).
In the whole ellipse use \(|\Im\theta|\le.09,\ |z|\le.074\).
Here \(\Re K>.065,\ |\log K|<3.16\).
These bounds give invariance of the disk and \(|\Phi'|<.3\).
On overlapping domains the fixed points agree by uniqueness.
The trial points in profile() must lie inside the appropriate disks.
Twice the fixed-point residual bounds their errors.

For \(|u|\le.034\) repeat the Rouché test of Paper75 at angular
heights \(.22,.26\), now using
\(|z(u)-z(0)|\le 1.67(.034)^2\) and
\(|\sqrt z-d|\le2|z-d^2|\). At both boundaries
\(|L|>10^{-5}\) and \(L\) has precisely two zeros per period in
each enclosed strip. The branches of these two zeros are analytic
in \(u\), modulo \(2\pi\). To see this, a multiple root would have
to be a critical point of \(f\) on the wall. Indeed the complex polar
level is regular and its tangent is nonzero, with angular component
one. On the wall the derivative of \(f\) is a sum of four simple
fractions with real poles and positive residues \(1,1,\nu,\nu\).
It cannot vanish off the real axis, since the imaginary parts have
the same strict sign there. On the real wall with \(Q,K>0\) its only
zero is the tangency. Thus the sole collision occurs at \(u=0\), where
the analytic contact coordinate of Paper75 gives two local branches
with coordinates \(\pm i u\). Continuation around zero consequently
does not interchange the branches.

On the small disk the contour at height \(+.26\) for the mean, with
the residue correction \(i(\tau-j)(\theta_+)\) at the branch in the
upper half-strip for real \(u>0\), gives an analytic continuation of
\(h\). In fact the shifted mean plus this correction agrees with the
real mean for real \(u>0\) by the residue theorem.
The periodic primitive \(j\) continues throughout the strip,
preserving its zero mean. Its bound on each horizontal line is
\(4\pi\sup |k|\).

On the other part of the ellipse, where \(\Re(u^2)>.0001\), use
the real angular contour. Here \(|L|>10^{-6}\) for either choice
of \(\sqrt z\). Otherwise, writing \(b=\sin(\theta-\arctan(e/c))\),
we would have \(|b|>.9\) and
\(|\sqrt z+d/b|<1.2\cdot10^{-6}\). The real wall radius
\(-d/b\) would therefore have squared radius within \(10^{-6}\)
of \(z\) and \(K>.064,\ Q>.925\). Along the segment in squared
radius between the two, the derivative of \(\log Q+\nu\log K\)
has modulus below two. The real wall level is at most \(-F\),
contradicting \(\Re(u^2)>.0001\). The logarithmic equation here
holds without a \(2\pi i\) ambiguity, by continuation or directly
by the bounds on \(f,Q,K\).

In this part the square root exists locally outside \(f=0\)
and is periodic in angle, since \(z\) depends only on \(J\) there.
Changing its sign amounts to shifting the angle by \(\pi\), leaving
the mean unchanged. At \(u=u_c\) we have \(z=0\)
with a simple zero in \(f\) and \(z_f=-1/(1+\nu J)\).
All factors extend analytically in \(\sqrt{-f}\) and the mean is
even in that local variable. It vanishes at \(f=0\), as follows
from the displayed integrands, so \(h/(F-u^2)\) extends analytically.
The ellipse has \(\Re u>-.005\), so the condition
\(\Re(u^2)>.0001\) implies \(\Re u>.01\) there.
The overlapping regions meet along one real segment and the overlap
is connected, since moving vertically toward that segment stays
in both regions. This proves analyticity on the full ellipse.

Useful coarse bounds in both domains are
\(|U|,|W|<.3,\ |J_\theta|<30,\ |Q|>.92,\ |K|>.047,\)
\(|Z|,|K+\nu pQ|,|K+\nu qQ|>.025\).
Consequently \(|z_\theta/(2z)|<1,\ |U_\theta|,|W_\theta|<.6\).
Substitution with \(|a_i|,|b_i|,|G|,|t_i|,|y_i|,|\gamma|<6\)
gives \(|E_0|,|n|,|\tau|,|k|<10^6,\ |j|<10^8\).
On the contours used for the mean, \(|\ell|<10^7\).
These bounds allow \(|h|<10^{20}\) throughout the ellipse.

## Certified angular quadrature at real levels

For real \(.034<u<u_c\), the script establishes
\(\Re L>10^{-5}\) in the angular strip of half-width \(H=.09\).
For \(u^2\ge .008\) it bounds the radius by the fixed-point identity.
For the rest, it checks the upper strip boundary on
1024 angular intervals and geometrically spaced bands in \(s=u^2\).
By conjugation and the minimum principle this suffices throughout.
The square root is analytic in this strip, since \(f\ne0\), and
the branch is fixed by the positive real radius. On the boundary
where the script evaluates square roots for the band \(s<.008\),
the principal choice agrees with continuation. In fact
\(|z-(1-e^f)|\le e^f(\exp(3.16\nu)-1)<.005\) throughout.

For real \(0<u<.034\) use \(H=.26\).
Let \(\theta_+\) be the pole in the upper half-strip and
\(b=\exp(i\theta_+)\). Find a complex root \(x\) of the wall level
equation and enclose it by a contraction using its derivative at
the trial center. The radius is at least four times the Newton
correction and the contraction factor is less than \(1/2\).
The code checks the small radial disk condition and
\(e^{-.22}<|b|<1\), using
\(b=(c+ie)(x-id)/\sqrt{d^2+x^2}\). Hence it has enclosed the
required root. Subtract from \(\ell\) the sum \(D\) of the two
periodic functions \(\frac12\cot((\theta-\theta_\pm)/2)\).
The result \(\ell_0=\ell-D\) is analytic in the strip. The boundary
distance of the poles in height exceeds \(.04\), so on both
boundaries \(|D|\le(1+e^{-.04})/(1-e^{-.04})<51\). Thus
\(|\ell_0|<2\cdot10^7\) throughout. On the real line the upper
cotangent term equals \(i/2+i\sum_{k\ge1}b^k e^{-ik\theta}\), and
the lower term is its conjugate. With hats denoting Fourier
coefficients in the basis \(e^{ik\theta}\), add back

\[
 \langle D(\tau-j)\rangle
 =-2\Im\sum_{k\ge1} b^k\big(\widehat\tau_k-\widehat k_k/(ik)\big).
\]

Here \(\widehat k_k\) means the coefficient of the density
\(v_\theta-n_f\) at frequency \(k\). In the larger family put
\(\ell_0=\ell,\ D=0\).

Sample on \(N\) equally spaced real angles. Compute the means of
\(E_0+\ell_0\tau\) and \((\gamma n-\ell_0)j\) by the trapezoidal
rule, using the discrete Fourier transform for the latter.
Keep both signs of the frequencies \(1,\ldots,N/2-1\) in the
primitive and use conjugation. The single integrand has modulus
below \(10^{22}\), and each of the two factors before taking a
primitive has modulus below \(10^{11}\) on the strip.
Writing \(r=e^{-H}\), the combined quadrature error is bounded by

\[
 100N\,10^{22} r^N/(1-r)^2 .
\]

Indeed the single mean aliases only frequencies that are nonzero
multiples of \(N\). Frequency pairs from the two factors give exact
contributions when the sum of their absolute frequencies is
less than \(N\), including with the omitted Nyquist mode.
At sum \(a\ge N\) there are \(4a\) pairs each having error at
most \(2\cdot10^{22}r^a\), by exponential decay on the strip.
For the separate cotangent sum use the same positive frequencies
below \(N/2\). The total error of truncation and aliasing is at
most \(10^{14}e^{-.13N}\). Each true coefficient at absolute
frequency at least \(N/2\) is used at most once as an alias and
once as a missing true term, with weights at most two, for each
of \(\tau,k\). Sum their geometric tails with \(|b|<1\).
Arb and Acb bound rounding in all these operations.

## Removing the cancellations and proving the sign

Let \(P\) be the degree-15 Taylor polynomial of \(h/(F-u^2)\)
at zero. The analytic function interpolated by the script is

\[
 R(u)=\frac{h(u)/(F-u^2)-P(u)}{u^{16}} .
\]

By [the inner comparison](../../Paper75/arxiv/fulltest.tex)
in Paper75 the coefficient error polynomial for the degree-23
jet of \(h(a(1+z))\) compared with \(-S T_{16}(z)\) has
absolute coefficient sum below \(10^{-6} S\).
Here \(S/a^{16}\) is between two and three.
Substitute \(x=1+z\). Each error coefficient in \(x\) is then
bounded by \(10^{-6} 2^{23} S<9S\).
Consequently \(|P_j|\le A_j a^{16-j}\) for \(0\le j<16\), with
\(A_j=(3(|[x^j]T_{16}(x-1)|+9)+a^2 A_{j-2})/F\) and both
negative-index terms zero. The resulting bound for
\(|P(u)|/|u|^{16}\) is below one both for \(|u|\ge.004\)
and for \(|u|\ge10^8 a\). On the ellipse boundary this gives
\(|R|<10^{64}\).

The code samples \(R\) at the \(n=720\) roots of the degree-\(n\)
Chebyshev polynomial, rescaled to \([0,u_c]\).
Since \(P\) is tiny at all these nodes, its absolute bound from
the preceding paragraph suffices. The script puts all of this
uncertainty into each node ball. Interpolate by the cosine transform.
The Chebyshev coefficients of the true function are bounded by
\(2\cdot10^{64}(1.3)^{-k}\). This follows by the substitution
\(u=(u_c/2)(1+(w+w^{-1})/2)\) and Cauchy's Laurent coefficient
estimate on \(|w|=1.3\).
Each omitted cosine aliases to a lower cosine up to sign or
vanishes on the nodes. Thus the uniform interpolation error is
at most \(4\cdot10^{64}\sum_{k\ge n}(1.3)^{-k}\). To bound
the error in the derivative with respect to \(u\), insert
\(2k^2/u_c\) in this sum, since \(\max |T'_k|=k^2\).

The script evaluates the interpolant on a uniform grid of
8192 angles. The error of linear interpolation between these
samples is at most \((2\pi/8192)^2/8\) times the sum of the
absolute interpolant coefficients weighted by \(k^2\).
Including all errors gives

\[
 R<-1110.51,\qquad |R|<1.17\cdot10^6,\qquad
 |R'|<2.89\cdot10^7\qquad (0\le u\le u_c).
\]

This proves \(h<0\) for \(10^8a\le u<u_c\).
For \(3a\le u\le10^8a\), write \(x=u/a\). The degree-16 Taylor
polynomial of \(h\), divided by \(u^{16}\), is within five of
\(-S T_{16}(x-1)/u^{16}\). Indeed, truncate the previous degree-23
comparison at degree 16 in \(x\). Each power of \(x\) retained,
after dividing by \(x^{16}\), is largest at \(x=3\).
Bounding the absolute binomial sums there gives at most
\((S/a^{16})10^{-6}4^{23}/3^{16}<5\).
Moreover \(T_{16}(x-1)/x^{16}\) is increasing for \(x\ge3\)
by factoring over its 16 roots in \((0,2)\). At three, its
product with \(S/a^{16}\) exceeds 32. The error from replacing
\(h\) by its degree-16 jet, again divided by \(u^{16}\), is at
most

\[
 u\big(F\sup |R'|+u\sup |R|+|P_{15}|\big)<1 ,
\]

by expanding \(h=(F-u^2)(P+u^{16}R)\). This proves negativity
on the intermediate interval as well.

For \(2a\le u\le3a\) put \(z=x-1\). The degree-23 comparison
and the tail estimate on \(|z|\le2\) in Paper75 give
\(|h/S+T_{16}(z)|<10^{-6}(z^{23}+1)\).
Since \(T_{16}(z)\ge z^{16}\) for \(z\ge1\) by doubling four times,
the error is less than \(.001 T_{16}(z)\).
Finally on \(0<u<2a\) the same comparison and Cauchy's derivative
estimate give closeness of \(-h/S\) to \(T_{16}\) within
\(2\cdot10^{-6}\) in value and \(z\) derivative.
Every zero lies where \(|T_{16}|<.005\).
This set has 16 components in \((-1,1)\), each with
\(|T'_{16}|>15\) by the Chebyshev derivative identity.
Each component has exactly one simple zero by monotonicity and the
endpoint signs. This completes the count for \(M\).
