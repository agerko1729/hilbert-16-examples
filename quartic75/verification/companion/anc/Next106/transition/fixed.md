# Thirty periodic orbits through the closest tangency levels

This note concerns the **fixed rational quartic** of
[Paper75](../../Paper75/arxiv/main.tex). It uses the proved estimates
and numerical checks in that paper, the
[escape result](../../After75/escape/barrier.tex), and the
[translated disk result](../../After75/wider/RETURN.md).
It is independent of the transition-integral model.

Retain the paper's notation and let

\[
 t=\epsilon=10^{-50\,000\,000},\qquad
 E=f_\epsilon^*=\log Q+\nu\log K^*+t\log|L|,\qquad a=a_* .
\]

**Exactly 30 periodic orbits meet the image of**

\[
   Q,K,K^*>0,\quad L\ne0,\quad E\ge f_\tau-(5.8a)^2 .
\]

A periodic orbit here means the image of a nonconstant periodic
solution. All 30 are hyperbolic. They are the 16 uncut cycles and the seven
closest chord pairs already counted in Paper75. In particular there
is no extra cycle in the intervening transition at the specified
value of \(t\). This is a local exclusion and gives no global upper
bound. The arguments below are internal research notes outside the
paper and the Lean formalization.

## Estimates on a hypothetical periodic orbit

Use \(\delta=10^{-50\,000}\), \(\eta=10^{-10\,000}\), and \(B=10^{100}\).
The two tolerances are distinct. By
[clearance](../../After75/escape/clearance.tex) any periodic orbit
of interest is a simple closed curve in the auxiliary plane of length
less than 30 on one side of the wall, with \(Q,K,K^*>0\). For
\(g_t=\log Q+\nu\log K^*,\ \sigma=t\gamma\) put

\[
 \Theta_t=\frac{\omega+t\omega_1+t b\,dx-T\,dg_t}{QK^*-\sigma T},
 \qquad G_t=(g_t-f)/t.
\]

The quotient for \(G_t\) extends through zero, with \(G_0=\nu K_1/K\)
where \(K^*=K+tK_1\). We have \(dE=t\gamma\Theta_t\) on trajectories
and \(\Theta_0=\psi\). On the whole periodic curve

\[
                  \operatorname{osc} E<10^{36\,000}t .
\]

Indeed clearance bounds \(Q>10^{-25}\) and
\(K^*,|QK^*-\sigma T|>10^{-17802}\). Substitution of the coefficient
bounds there gives \(|\Theta_t|<10^{35700}\). Also
\(|g_t-f|<10^{18000}t\), since \(K>10^{-17802}\).
The orbit therefore satisfies \(f\ge f_\tau-10^{-40}\), using
\(|L|<2\). Consequently \(|(x,y)|<.268,\ Q>.928,\ K>.06\)
by the geometry bounds of
[mixbound75](../../Paper75/arxiv/mixbound75.tex). Here we have
the much sharper estimates

\[
   |\nabla f|<2,\quad \|\nabla^2 f\|<10^5,\quad
   |G_t|+|\nabla G_t|+|\Theta_t|<10^{25},
   \qquad \operatorname{osc} E<10^{27}t .
\]

For example use the degree and coefficient bounds of the paper,
\(|\nabla K|<8\), and \(QK^*-\sigma T>.05\).
At the contact \(A=(x_\tau,-d)\) we have \(0.4<f_y(A)<1\).
In fact \(f_x(A)=0\), and \(-f_r(A)\ge2|A|\) along the ray
from the origin. Strong concavity gives

\[
                 f(w)-f_\tau\le f_y(A)L(w)-|w-A|^2 .
\tag{1}
\]

If \(E\ge f_\tau+\eta\) anywhere, then \(f\ge f_\tau+\eta/2\)
there. That point lies in the translated disk of the preceding
result, since the center shift is less than \(10^{22}t\) and
the gradient is bounded. This already assigns the orbit to the
16 uncut cycles. Otherwise \(E<f_\tau+\eta\) everywhere.
If \(|L|\ge t\), then \(f\le E+10^{26}t\), since
\(|\log t|<10^9\). If \(|L|<t\), inequality (1) gives
\(f-f_\tau<t\). Thus in the remaining cases

\[
             -10^{-40}\le f-f_\tau\le 2\eta .
\tag{2}
\]

## The thin band on the lower side

Suppose an orbit has \(|E-f_\tau|\le2\eta\) at some point.
It then has \(f-f_\tau\ge-3\eta\) throughout. For \(L<0\),
(1) confines it and its interior to \(|w-A|\le2\sqrt\eta\).
The identity in
[inner.tex](../../Paper75/arxiv/inner.tex) for \(C'(s)\) gives

\[
  [d\psi]_{dx\wedge dy}(A)
     =-\tfrac34 c_3\sqrt{-f_w''(x_\tau)/2}\ f_y(A) .
\]

Indeed the contact density in \(d\zeta\wedge ds\) is
\(-3c_3/4\) by the leading term of \(C'(s)\).
The chord check gives \(c_3<-10^{-330}\) (use the first
entry of the scaled coefficient enclosure and \(a<3\cdot10^{-22}\)).
Also \(-f_w''/2\ge1\). Thus \(d\Theta_t\) is strictly positive
throughout this ball. For an explicit error, the spatial gradients
of its density and the parameter derivative there are bounded
by \(B\). On the complex coordinate polydisk of radius
\(10^{-5}\) about \(A\) and \(|t|\le10^{-30}\) the denominators
in \(\Theta_t\) are separated from zero by .03, its coefficients
are below \(10^8\), and Cauchy's estimates on the inner half
give the stated bounds. Stokes contradicts
\(\oint\Theta_t=0\).

## The thin band on the upper side

Again suppose \(|E-f_\tau|\le2\eta\) somewhere. On (2)
the radius from the origin exceeds .2. For \(L>0\) the
radial coefficient of \(dE-t\gamma\Theta_t\) is strictly
negative. Indeed \(f_r\le-2r\), the smooth corrections are
below \(10^{26}t\), and the positive part of \(tL_r/L\)
is at most \(t/d\). This form has the same kernel as the
physical orbital equation. The angle traverses strictly
monotonically, once by simplicity of the curve. Take increasing
angle \(\theta\) of \((U,W)\), starting at the upward vertical
in \((x,y)\). Use \(s=f-f_\tau\) as radial coordinate.
The orbit is a closed graph \(s(\theta)\), with \(|s|\le4\eta\).
Write \(s_0=E(\theta_0)-f_\tau\), so \(|s_0|\le3\eta\).

Let \(s_c(\theta)\) be the graph of the centered oval of
offset \(s_0\) clipped to \(L\ge0\). In other words, shorten a
radius to the wall if necessary. Then

\[
              |s-s_c|< B t .
\tag{3}
\]

If \(L\ge t\) then \(|s-s_0|<10^{28}t\), and \(s_c\) lies
between \(s\) and \(s_0\) when clipping is needed.
If \(L<t\), the radial distance to the wall is less than
\(2t\), since \(-L_r=(d-L)/r>1/2\).
Thus the centered offset at the wall differs from \(s\)
by less than \(4t\). Also \(s\ge s_0-10^{28}t\), and
\(s_c\) is the larger of the wall offset and \(s_0\).
This proves (3) without estimating \(\log L\) on a wall passage.

In the \((\theta,s)\) chart write

\[
 \Theta_t=A_t\,d\theta+B_t\,ds=dJ_t+N_t\,d\theta,\qquad
 J_t(\theta,s)=\int_0^s B_t(\theta,v)dv,\quad
 N_t=A_t-\partial_\theta J_t .
\]

All these functions are periodic. On \(|s|\le10^{-6}\) real
the absolute bounds \(B\) suffice for \(N_t,J_t,L,G_t\) and
their \(s,t\) derivatives through total order two, for
\(|t|\le10^{-31}\). To verify them use the complex angular
domain from inner.tex, \(|\Im\theta|\le.30,\ |s|\le10^{-5}\),
with \(|U|,|W|<.3,\ |Q|>.9,\ \Re K>.04\).
There the first coordinate derivatives are bounded by 5,
\(|K_1|<10^{17}\), and for complex \(|t|\le10^{-30}\) the
denominator has modulus above .03. Direct substitution bounds
\(A_t,B_t\) by \(10^8\) and \(G_t\) by \(10^{20}\).
Cauchy on smaller disks gives the asserted derivative bounds,
including one angular differentiation of \(J_t\).

We compare the closed graph to the first variation at the
ordinary offset \(\eta\). Use

\[
 \begin{split}
 H(\theta)&=\gamma\int_{\theta_0}^{\theta}\Theta_0
             \big|_{s=\eta}-G_0(\theta,\eta)-\log L(\theta,\eta),\\
 M(\eta)&=\int_{\theta_0}^{\theta_0+2\pi}
       \left(\partial_t N_0(\theta,\eta)+
                    \partial_s N_0(\theta,\eta)H(\theta)\right)d\theta .
 \end{split}
\tag{4}
\]

The derivative \(\partial_t N_0\) denotes evaluation at \(t=0\).
For the second identity start the ordinary return with
\(E=f_\tau+\eta\) fixed and differentiate
\(s+tG_t+t\log L=\eta+t\gamma\int\Theta_t\)
at zero. The graph derivative is \(H\). Its endpoint values
agree since the full test at order zero vanishes, so the exact
differential \(dJ_t\) contributes nothing at first order.
The first derivative of \(\int\Theta_t\) is \(M(\eta)\) by
mixbound75. Since \(L(\theta,\eta)\ge\eta\) by (1), we have
\(|H|<20B\).

Discard temporarily angles where \(L(\theta,\eta)\le\sqrt\eta\).
Their total length is at most \(100\eta^{1/4}\). In fact (1)
puts these points within \(\eta^{1/4}\) of \(A\), and their
radii are greater than .2. At all other angles the centered
offset \(s_0\) needs no clipping since the change of \(L\)
is at most \(4B\eta\). The exact graph identity gives

\[
 (s-s_c)/t=\gamma\int_{\theta_0}^{\theta}\Theta_t
                       \big|_{\text{orbit}}-G_t(\theta,s)-\log L(\theta,s).
\]

The partial integral differs from that in (4) before multiplication
by \(\gamma\) by less than \(100B\eta\). Use the two endpoint
values of \(J_t\) and the integral of \(N_t\) to see this directly.
The logarithms differ by at most \(10B\sqrt\eta\) here.
On the discarded angles (3) and the bound on \(H\) still apply.
Consequently

\[
    \int\big|(s-s_c)/t-H\big|\,d\theta <10^5 B\,\eta^{1/4}.
\tag{5}
\]

Subtract the integral on the clipped graph from that on
the periodic graph, using \(N_t\,d\theta\) on the latter
and \(N_0\,d\theta\) on the former. Both exact terms vanish.
Taylor's formula, (3) and (5) give

\[
  0=C_{\rm clip}(s_0)+t\{M(\eta)+R\},\qquad
              |R|< B^4\eta^{1/4}<10^{-400}.
\]

For instance, outside the error in (5) multiplied by \(B\),
the per-angle error after division by \(t\) is bounded by
\(10B(1+B)(\eta+Bt)\) from the second derivative bounds.
Here \(C_{\rm clip}(s_0)=0\) for \(s_0\ge0\), and otherwise
equals \(C(s_0)\) from the paper. It is nonpositive since
\(c_3<-10^{-330}\) and the remaining series after division
by \((-s_0)^{3/2}\) is bounded by
\(6\eta(.003)^{-5}\). Also \(M(\eta)<-10^{-345}\) by
[fulltest](../../Paper75/arxiv/fulltest.tex) at
\(z=\sqrt{\eta}/a-1\), using \(T_{16}(-1)=1\),
\(\sup|T_{16}'|\le256\) on the real unit interval and
the polynomial and tail errors there. These signs contradict
the displayed zero identity.

## Reaching the section for the remaining clipped levels

It remains to consider an orbit with \(E<f_\tau-2\eta\)
everywhere. Its energies still satisfy

\[
             f_\tau-(6a)^2<E<f_\tau-2\eta
\tag{6}
\]

by the meeting hypothesis and the oscillation estimate.
We show that the orbit has a mark covered by the
[exterior estimate](../../Paper75/arxiv/exteriorquant.tex).
Indeed \(h=\exp(mE)>\exp(-736\cdot0.08)>10^{-26}>\delta\)
and \(E<f_\tau-\delta\) in (6). The geometry and coefficient
hypotheses are verified in Paper75, and \(t=\delta^{1000}\).

In fact a stronger conclusion holds. **Every positive-conic
periodic orbit wholly below \(f_\tau-2\eta\) is detected by
that section return**, even without the lower bound in (6).
Indeed \(h=\exp(mE)>10^{-17802}>\delta\) by clearance.
Use polar coordinates about \(A_\pm=(x_\tau,-d\pm t)\)
on the respective side. The function \(E\) is strictly
concave on the convex open set \(Q,K^*>0,\ \pm L>0\),
since the logarithms of the two strictly concave quadratics
are strictly concave and \(\log|L|\) is concave there.
We have \(E(A_\pm)>f_\tau-\eta/2\). On the periodic
curve, concavity gives

\[
       dE(w)(w-A_\pm)\le E(w)-E(A_\pm)<-\eta .
\]

Subtracting \(t\gamma\Theta_t(w)(w-A_\pm)\) keeps the sign
strict by the original global bound on \(\Theta_t\) and
\(|w-A_\pm|<2\). Thus the angle about \(A_\pm\) is strictly
monotone, winding once by simplicity. Each orbit crosses
exactly once the vertical ray from \(A_\pm\) away from
the wall.

At this crossing \(|L|\ge t\), so \(|f-E|<10^{18001}t\)
by the global estimate, and \(f<f_\tau-\eta\).
On the vertical ray from \(A\), the restriction of \(f\)
is strictly concave, starts at \(f_\tau\) and approaches
\(-\infty\) at the ellipse. At all values below
\(f_\tau-\eta\) the derivative in outward distance is
less than \(-\eta/2\), by the tangent-line bound and
the diameter bound 2. Hence the crossing is within
\(2\cdot10^{18001}t/\eta<\delta^{10}\) of the nominal
section point at \(f=E\). It is the unique continued
mark in that interval used by exteriorquant. Both this
mark and the constructed return have \(|L|>\delta^6>t\)
by that result (the nominal \(|L|\) is at least
\(\delta^3\)). They therefore belong to the same ray,
and its unique intersection forces them to coincide.

## The seven pairs exhaust this section range

For a mark with energy (6), write \(E=f_\tau-v^2\),
\(\lambda=v/a\). Use the intervals and scaled coefficients
from [chord_slope](../../Paper75/arxiv/chord_slope.tex).
On \(0<\lambda\le6\) the function
\(10^{386}C(-v^2)/\lambda^3\) lies between the two polynomials
in \(z=\lambda^2\)

\[
 \sum_{i=0}^7 l_i z^i-10^{-17},\qquad
 \sum_{i=0}^7 (l_i+10^{-10})z^i+10^{-17},
\]

where \(l_i\) are the lower endpoints from
[chord_slope.py](../../Paper75/arxiv/anc/chord_slope.py).
Subtract \(9\cdot10^{-5}\) from the first and add it
to the second. Each still has opposite strict signs at
the ends of each of the seven disjoint narrowed intervals,
since the paper checks the endpoints using the whole
coefficient boxes and a margin \(10^{-4}\). Each polynomial
has degree seven. Each therefore has exactly one simple
root in each interval and no further root. Their signs
agree everywhere outside the seven intervals. This gives

\[
             |C(-v^2)|>9\cdot10^{-391}\lambda^3
\]

outside them. Since \(\lambda>\sqrt\eta\), the lower bound
exceeds \(\delta\). The exterior estimate rules out fixed
points there. Inside the intervals it gives strict
monotonicity by the chord slope bound. These arguments
work on both sides since the lower limiting test is
\(-C(-v^2)\). Hence the 14 cycles found there in the paper
exhaust the marks (6).

All 14 lie in the specified range at their marks since
\(\lambda<5.24\) in the seven intervals. The 16 uncut
cycles have marks with \(E>f_\tau+10^{-50}\) by the
ordinary windows. This proves the asserted count. The
numerical inputs can be rechecked by the existing Paper75
and After75 verifiers. The optional short script
[sandwich.py](sandwich.py) rechecks the last polynomial
argument with exact rational arithmetic.
