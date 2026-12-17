# Detecting every periodic orbit between the conics

This note concerns the fixed planar quartic of [Paper75](../../Paper75/arxiv/field.tex).
We use its notation, especially
\(f=\log Q+m^{-1}\log|K|\), \(E=f^*+\epsilon\log|L|\), and
\(\alpha=(QK^*-\sigma T)(dE-\sigma\Theta)\).
Here \(\psi\) and \(\Theta\) are the two smooth differentials of
[the return estimate](../../Paper75/arxiv/exteriorquant.tex).
We rely on that estimate and on [the clearance theorem](../../After75/escape/clearance.tex).
The argument below has no Lean verification.

## Statement

Let \(\Gamma\) be the auxiliary image of a nonconstant periodic orbit
in \(K<0\), let \(s=\operatorname{sign}L\), and take \(F\) to be the
value of \(E\) at any one point of \(\Gamma\).
There are only the following possibilities.

* Away from the saddle, one of the components of
  \(Q>0,\ K<0,\ sL>0,\ f>F\) has boundary integral of \(\psi\)
  of absolute value less than \(10^{-1\,000\,000}\).
  Below the saddle use the whole annular half. Above it use the
  component on the same side of \(W=0\) as the orbit. The deficit
  from the peak exceeds \(10^{-10\,000}\). For a minor component the
  deficit from its cut contact also exceeds \(10^{-10\,000}\).
* Within \(16\cdot 10^{-4\,000\,000}\) of the saddle height the same
  bound holds for one of the two lobe integrals on side \(s\)
  at the saddle, or their sum. All boundaries are oriented
  counterclockwise.

Moreover, outside this saddle band, for the annular half or the
component containing the peak, the orbit intersects the ray
\(U=0,\ sW>r_q\) exactly once.
Thus, if the quantitative contour estimates place the small integral
only in one of the fifteen original negative brackets, a section mark
in that bracket detects this orbit. One may take \(F\) at the mark
itself. We explain the uniqueness step at the end.

## Estimates for the interior

Write \(R=-K\),
\[
 \lambda=10^{-20\,000},\quad
 a=10^{-10\,000\,000},\quad b=10^{-4\,000\,000},\quad
 l=10^{-10\,000}.
\]
Clearance gives \(e^{mE}>10^{-17\,802}\), \(Q>10^{-25}\), and
\(R>10^{-17\,802}\) on \(\Gamma\). The Jordan interior \(\Omega\)
has closure in \(Q>0,\ R>0,\ sL>0\). Indeed each excluded closed
region connects to infinity avoiding the orbit. For the closed
ellipse this uses its intersection with the line \(L=0\).
The lower bounds for \(Q,R\) also hold on the closure, since neither
has a minimum in the open region. The one critical point of each
quadratic, the origin, lies outside it.

Apply the size estimates in the return proof with tolerance
\(\lambda\), wherever \(Q,R>\lambda/15\) in the unit disk. Their
pointwise proof applies throughout this set and at distance up to
\(\lambda^4\) from it. In particular
\[
 |df|<\lambda^{-2},\quad \|D^2 f\|<\lambda^{-3},\quad
 \|\psi\|_{C^1}<\lambda^{-7},\quad
 \|\Theta-\psi\|_{C^1}+\|f^*-f\|_{C^2}<\epsilon\lambda^{-15}.
\]
The data and \(\gamma\) satisfy the coefficient bounds by the
[paper's final proof](../../Paper75/arxiv/main.tex). The factor
\(QK^*-\sigma T\) is nonzero in this region.
The clearance proof gives length at most 24 in the centered square of
side two. Hence integration of \(dE=\sigma\Theta\) along the orbit
gives \(|E-F|<10^{-49\,000\,000}\). Stokes' theorem gives
\[
              \int_\Omega d\Theta=0 .                       \tag{1}
\]
Throughout \(\Gamma\), \(f>F-b\), since \(|L|<2\).
Where \(sL\ge a\) on \(\Gamma\), we also have \(f<F+b\).

Put \(U=r\cos\theta,\ W=r\sin\theta,\ J=p+(q-p)\sin^2\theta\).
For \(1/\sqrt J<r<1\),
\[
 f=\log(1-r^2)+m^{-1}\log(Jr^2-1),\qquad f_{rr}<-2 .
\]
Thus \(f\) has no local minimum here and \(f>F-b\) throughout
\(\overline\Omega\). Any component of \(f>F+2b,\ sL>a\)
in the negative region is disjoint from \(\Gamma\).
It either lies wholly in \(\Omega\) or misses \(\Omega\).
The same dichotomy holds for a higher threshold.

The area of \(u<f<u+w\) in this region, for any \(u\) and \(w>0\),
is at most \(4\pi\sqrt w\). On either side of the radial maximum,
a radial interval of length \(k\) costs at least \(k^2\) in height
by \(f_{rr}<-2\) and monotonicity. Integrate the two length bounds
in polar coordinates using \(r<1\). The strip \(0<sL\le a\)
adds area at most \(2a\).

## Lobes and the cut

The angular stationary points are the axes by
\(f_\theta=2(q-p)r^2\sin\theta\cos\theta/(mR)\).
The radial maximum occurs at
\(r_J^2=1-m(1-1/J)/(m+1)\), with value increasing in \(J\).
Thus the negative superlevel has the annular and two-disk geometry
of the paper. Denote by \(M_p,M_q\) the two critical heights
(saddles and peaks). At \(M_p\) the two open disks have closures
meeting at the saddles. The two outer intervals on the cut lie in
opposite signs of \(W\). Their maxima have heights \(f_i\), where
\(i=\operatorname{sign}W\) on the interval. We call the side \(s=i\)
of a disk major and \(s=-i\) minor.

The following numerical inequalities are verified by
[geometry.py](geometry.py) using the original input digest.

* \(M_p<f_+<f_-<M_q\), with successive gaps over \(10^{-4}\).
* At a wall maximum, in the coordinate box of radius \(10^{-12}\)
  in \(U,W\), \(0.01<i f_y<100\) and \(|[d\psi]|>10^{-5}\).
  Here brackets denote the coefficient in \(dU\wedge dW\).
* In like boxes at \((0,\pm r_q)\) the Hessian of \(f\) has both
  diagonal entries below \(-1\), with off-diagonal magnitude
  below \(0.001\), and \(|[d\psi]|>10^{-5}\).
* In like boxes at \((\pm r_p,0)\) the Hessian has \(f_{UU}<-1\)
  and \(f_{WW}>1\). At all four axial points \(|L|>0.001\).
  A peak has \(\operatorname{sign}L=\operatorname{sign}W\).
  The saddles have opposite signs of \(L\).

The same cut topology holds if the line is moved to \(sL=a\).
Here are details covering changes of component at a contact.
On the lines \(y=-d+\xi,\ |\xi|\le a\), the circle and ellipse
still intersect transversely in two points each. Their roots
remain ordered and the two outer intervals stay on the same
respective sides of \(W=0\). This follows by the quadratic
formula, or by the checks in geometry.py. On each interval
\(f_{xx}<-2\), by factoring \(R\) in \(x\) and differentiating
\(\log Q\). The maxima vary by less than \(b\) in height,
since the displacement of the maximizing \(x\) is at most
\(\lambda^{-3}a\) by this concavity and the bound on \(D^2 f\)
near the original maximum. The end values there are \(-\infty\).

Below \(M_p\) each outer interval therefore cuts the annulus
from one boundary to the other exactly once. The two arcs cut
it into two connected pieces, one on each side. The boundary
assignment holds first at low levels and persists up to \(M_p\)
by transversality. Above \(M_p\) each disk is cut by at most
one chord, which separates it into two connected pieces if
present. If the line is tangent or disjoint, the open disk
is on the major side. These facts follow also by the Jordan
curve theorem applied to the single interval inside the open
disk. At \(M_p\) one can take the union of the open disks
at all higher levels in each sign of \(W\). Both lobes remain
connected on each side since the corresponding pieces are
nested. These descriptions apply to \(sL>0\) and \(sL>a\).

## A component must be enclosed

The boundary has vector-field index one. This follows from the
turning number of the tangent to a regular Jordan curve. Reversing
the field or multiplying it by a scalar of constant nonzero sign
does not change this index. We work with the coefficients of
\(B=dE-\sigma\Theta\), which differ from a vector field tangent
to the orbit by a constant rotation and such a scalar.

At an interior zero with \(sL\ge a\), we have
\(|df|<10^{-38\,000\,000}\), by the bound on \(f^*-f\),
the bound on \(\Theta\), and \(\epsilon/a\).
The radial derivative gives \(|r-r_J|\le |df|/2\).
The angular derivative above, with \(r>1/4\), \(R<15\)
and \(q-p>10\), gives
\(|\sin\theta\cos\theta|<10^5 |df|\).
Each such zero is within \(10^{-30\,000\,000}\) of an axial
critical point, by these inequalities and
\(|dr_J/dJ|<3\) on \([p,q]\). The Jacobian of \(B\) differs from
the Hessian of \(f\) by less than \(10^{-28\,000\,000}\)
there, using \(\epsilon/a^2\). At any such zero near a saddle
the determinant is negative by the Hessian test, so the index
is \(-1\).

At an interior zero with \(sL<a\), the tangential coefficient
gives \(|f_x|<10^{-49\,000\,000}\). Projecting to \(L=0\)
changes \(f_x\) by at most \(\lambda^{-3}a\). The projection
stays in \(Q,R>0\) by the bounds for \(\overline\Omega\)
and the increment of the quadratics. Strict concavity on the
line now places the zero within \(10^{-9\,000\,000}\) of the
corresponding wall maximum. In particular \(i=\operatorname{sign}W\)
there. The normal coefficient gives
\(|f_y+\epsilon/L|<10^{-49\,000\,000}\), hence \(s=-i\) and
\(\epsilon/200<sL<200\epsilon\).

Consequently \(\Omega\) must contain at least one zero near
a peak or a wall maximum. Otherwise all interior zeros are
simple of index \(-1\), and there are finitely many by
compactness and absence of boundary zeros. This contradicts
the index sum on the Jordan interior. This reasoning requires
no simplicity assumption at the two other types of zeros.

For \(F>M_p+16b\), the connected interior lies in a single
sign \(i\) of \(W\), since \(f>F-b>M_p\). In the major
piece the required zero is near the peak. In the minor piece
it is near the contact. Let \(F_0=M_q\) in the major case
and \(F_0=f_i\) in the minor case. We claim \(F<F_0-l\).
Otherwise \(\Omega\) is confined to the corresponding box
of radius \(10^{-12}\). At a peak, on the circle of radius
\(10^{-13}\) about it, the negative Hessian gives
\(f\le M_q-10^{-27}\). At a wall maximum, in local coordinates
\(x-x_i,sL\), use the open rectangle
\(|x-x_i|<10^{-13},\ 0<sL<10^{-13}\).
Throughout it \(f\le f_i-(x-x_i)^2-0.01sL\) by the
tangential concavity on the cut and the normal derivative
bound on the minor side. The three edges inside \(sL>0\)
are therefore below \(f_i-10^{-27}\). In both cases the
required zero lies inside the small neighborhood. Its
perimeter in the half-plane misses \(\Omega\) since \(f>F-b\)
there. Connectedness confines the entire interior to that
neighborhood. The verified density sign there carries over
to \(d\Theta\) by the \(C^1\) bound for \(\Theta-\psi\).
This contradicts (1). As \(f_i<M_q\), the claimed peak
deficit follows also in the minor case.

Now choose a threshold \(H\) according to
\[
 H=F+4b\quad (|F-M_p|>16b),\qquad
 H=M_p+32b\quad (|F-M_p|\le16b).
\]
At least one component of \(sL>a,\ f>H\) in the negative
region lies in \(\Omega\). Indeed, a zero near a peak already
lies in that set. Its height \(f\) differs from \(M_q\)
by less than \(b\). For a zero near a wall maximum, move
at fixed \(x\) into the minor side to \(sL=2a\). All along
this segment \(|f-f_i|<b\) by the distance and gradient
estimates and \(|E-f|<b\) since \(sL\ge\epsilon/200\).
The gap \(f_i-H>2b\) follows from the height ordering if
\(F\le M_p+16b\) and from the deficit just proved otherwise.
Hence the segment avoids \(\Gamma\) by its energy and its
endpoint lies in the set. The component dichotomy completes
the proof.

## Replacing the interior by disks

Off the saddle band, take \(D\) to be the component with
threshold \(F\) and original cut, as specified in the statement.
If \(F<M_p-16b\), the set with cut \(sL>a\) and threshold
\(H\) has just one component. If \(F>M_p+16b\), it has
just one component with the orbit's sign of \(W\).
In both cases this component lies in \(\Omega\).
In the saddle band take \(D\) to be the union of the open
lobes at threshold \(M_p\), on side \(s\), for precisely
the signs of \(W\) whose components at \(H\) with \(sL>a\)
lie in \(\Omega\). This is a nonempty selection, with each
lobe used once.

In either case every point of the symmetric difference
\(D\mathbin{\triangle}\Omega\) is either in the thin strip
or in the band between \(\min(F-b,M_p)-b\) and \(H\)
in the saddle case, between \(F-b\) and \(H\) otherwise.
Indeed above \(H\) outside the strip, the two sets agree
component by component. The area bound gives
\[
 |D\mathbin{\triangle}\Omega|\le 4\pi\sqrt{50b}+2a.
\]
The same size estimates apply to \(\overline D\) as to
\(\overline\Omega\), since \(Q^m R\ge\exp(m(F-16b))>
10^{-17\,803}\) on it. The differential \(\Theta\) is smooth
even at \(L=0\) on these contours. Stokes' theorem, applied
separately to each piece at a saddle, now gives
\[
 \left|\int_{\partial D}\psi\right|
 \le 2\lambda^{-7}(4\pi\sqrt{50b}+2a)
       +2\pi\epsilon\lambda^{-15}<10^{-1\,000\,000}.
\]
The boundaries are piecewise smooth, including at the
nondegenerate saddles by the Morse lemma. At a cut contact
one uses the full contour for the major disk.

## The mark and uniqueness

When \(D\) is the regular annular half or the piece containing
the peak, the trimmed component at \(H\) contains \((0,s r_q)\).
Thus the ray \(U=0,\ sW>r_q\) starts in \(\Omega\) and
exits across \(\Gamma\). It has \(sL>0.001\) up to \(r=1\).
At every crossing, \(f<F+b\le M_q-l+b\), with the last
inequality also valid in the annular case. Radial concavity
gives \(-f_r\ge 2\sqrt{M_q-f}\) on \(r>r_q\), by integrating
\(2f_r f_{rr}\ge -4f_r\) from \(r_q\).
The radial coefficient of \(B\) is strictly negative there,
by the estimates for \(f^*-f,\sigma\Theta\) and \(\epsilon/L\).
The crossings are all transverse with the same orientation.
A Jordan boundary alternates entrance and exit on the ray,
so there is exactly one crossing.

One may repeat the argument taking \(F=E\) at this crossing.
If this places \(F\) in a negative bracket of Paper75, the
mark is the one used in the return estimate. For example,
\(|f-F|<10^{-49\,000\,000}\) on the ray at this mark,
and the radial derivative bound above gives distance at most
\(|f-F|/(2\sqrt{l-b})<(10^{-50\,000})^{10}\) from the
outer intersection at \(f=F\). The derivative bound holds
on the whole segment between the two points since \(f\)
is decreasing there. On the
ray \(E\) is strictly decreasing on that small neighborhood.
The first return must fix this mark by the unique crossing
and periodicity.

Use \(\delta=10^{-50\,000}\) as in Paper75. On each negative
bracket, the derivative of the actual normalized displacement
at every zero has the same strict sign. In the six annular
brackets this follows from the signed slope of \(I(h)/h\)
in \(F\) and the \(C^1\) error. In the other nine brackets,
at each zero the derivative differs from \(m I'(h)\) by at
most \((m+1)\delta\), and \(I'(h)\) has fixed sign and
magnitude at least \(4\cdot10^{-15}\) throughout.
A differentiable function with nonzero endpoint values on
a compact interval and simple zeros with the same crossing
direction has at most one zero. Thus every such mark belongs
to the already counted orbit in its bracket.
