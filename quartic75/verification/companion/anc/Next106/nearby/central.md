# Stability of the exact central count

Assume the uniform clearance estimate for quartics sufficiently
close to the [specified field](../../Paper75/arxiv/field.tex).
Then every such quartic, after restricting to a sufficiently
small open coefficient neighborhood, has **exactly 60
nonconstant periodic orbit images meeting \(K>0\)** in the
original auxiliary chart. Of these, 38 have \(L>0\) and
22 have \(L<0\). All are hyperbolic. The statement allows
arbitrary changes in the 30 planar coefficients. The chart,
the conics and the number \(t=\epsilon=10^{-50\,000\,000}\)
are fixed. No size for the neighborhood is obtained.

The following weak consequence of uniform clearance suffices.
For some fixed \(\ell>0\) and all sufficiently close quartics,
any periodic orbit meeting \(K>0\) in the chart avoids \(Z=0\)
and is entirely contained in the image of

\[
  B=\{Q\ge10^{-20\,000},\ K\ge10^{-20\,000},\ |L|\ge\ell\}.
\tag{1}
\]

This set is compact and the coordinate change is regular on
a neighborhood of it. The chart can be used directly on
the perturbed planar vector fields. Estimates involving the
special form of the field below apply only to the original
field.

## Equilibria of the original field on the compact set

On \(B\), the fixed shift \(K^*=K+tK_1\) gives
\(K^*>10^{-20\,000}/2\) and
\(H=QK^*-\sigma T>10^{-40\,000}/4\). Put

\[
  g_t=\log Q+\nu\log K^*,\quad E=g_t+t\log|L|,\qquad
  \Theta_t=(\omega+t\omega_1+t b\,dx-T\,dg_t)/H .
\]

The orbital form is \(\alpha=H(dE-\sigma\Theta_t)\).
On \(B\) we have \(\|\Theta_t\|<10^{60\,010}\).
For instance the bounds in
[clearance](../../After75/escape/clearance.tex) give
\(\|dQ\|<3,\ \|dK^*\|<30,\ |T|<30\) and
\(\|\omega+t\omega_1+t b\,dx\|<1000\) at radii below one.
Consequently \(\|\nabla E\|<10^{60\,010}t\) at any
equilibrium in \(B\).

On each convex component \(Q,K^*>0,\ \pm L>0\) we have
\(\nabla^2 E\le-2I\). Indeed this holds for \(\log Q\),
and the other two summands are concave. Integration
on the line segment between two points in that component
gives

\[
        2|w-v|\le\|\nabla E(w)-\nabla E(v)\| .
\tag{2}
\]

On the upper side use \(v=0\). On the lower side take
\(v=A-(0,t/f_y(A))\) in \((x,y)\) coordinates, with
\(A=(x_\tau,-d)\) the unperturbed tangency point.
Both reference points are in the indicated domains.
At either reference \(\|\nabla E(v)\|<10^{26}t\).
On the upper side \(\nabla f(0)=0\), and on the lower
side \(t/L(v)=-f_y(A)\) and \(f_x(A)=0\). For the
errors use \(0.4<f_y(A)<1\),
\(\|\nabla^2 f\|<10^5\) and
\(\|\nabla(g_t-f)\|\le10^{25}t\) near the reference
points, as in [the fixed-field estimates](../transition/fixed.md).
Thus (2) puts any equilibrium in \(B\) within
\(10^{60\,011}t\) of 0 or \(A\), respectively.

On the upper side the [translated disk proof](../../After75/wider/RETURN.md)
gives a unique equilibrium \(o_t\) within the .001 ball.
It is hyperbolic. To see the strictness at the equilibrium
itself, recall the relative radial change \(C(t,r)\) in that
proof. For \(0<r\le10^{-20}\) the lower bound is

\[
                C(t,r)/t^2>10^{-8}-2\cdot10^{96}t .
\]

Continuity through zero gives the corresponding non-strict
lower bound at \(r=0\), which is still positive. The linear
field has nonreal eigenvalues since its angle velocity is
strict on all directions by the radial coefficient bound
there. Its counterclockwise one-turn radial factor is
\(1+C(t,0)\), as follows by linearizing the angular
equation \(r'=rN\) at zero. A linear field with pure
imaginary eigenvalues would have factor one. Thus this
equilibrium is a sink or a source, depending on the
time orientation.

On the lower side the same small neighborhood of \(A\)
used for Stokes in fixed.md has
\([d\Theta_t]_{dx\wedge dy}>0\) and
\(\|D\Theta_t\|<10^{100}\) by its Cauchy estimates.
It contains the entire ball of radius \(10^{60\,011}t\).
Identify the form \(dE-\sigma\Theta_t\) with its
coefficient vector \(V\). The symmetric part of \(DV\)
is negative definite, by the Hessian bound and
\(0<\sigma<t\). In particular \(\det DV>0\).
The Jacobian of the rotated field \((-V_y,V_x)\) has
the same positive determinant and trace
\(\sigma[d\Theta_t]_{dx\wedge dy}\ne0\), where the
subscripts of \(V\) denote components. Hence every
equilibrium there is a hyperbolic sink or source.
Coordinate changes and multiplication by a nonzero
smooth scalar preserve this property. This proves it
for all equilibria in (1), irrespective of whether
both sides contain such a point. By compactness and
isolation there are finitely many.

## Compactness rules out further orbits

Work now in the physical plane. Coefficient convergence
gives \(C^1\) convergence on any compact neighborhood of
the image of \(B\). The [fixed count](../transition/central.md)
gives 60 hyperbolic periodic orbits. By the implicit
function theorem on their transverse returns, these
persist, distinctly and with the same region memberships,
for all sufficiently nearby fields.

For clarity, extra periodic orbits of such fields avoid
fixed open neighborhoods of the following points.

* Every equilibrium of the fixed field in the image of
  \(B\). Reverse time if necessary to make it a sink.
  For its linearization \(A_0\), the positive definite
  matrix
  \[
           P=\int_0^\infty e^{sA_0^{\mathsf T}}e^{sA_0}\,ds
  \]
  satisfies \(A_0^{\mathsf T}P+PA_0=-I\). Center the
  quadratic \(u^{\mathsf T}Pu\) on the continued
  equilibrium of the nearby field. On a small ball
  its time derivative is at most \(-|u|^2/2\), by
  uniform closeness of the Jacobians there to \(A_0\).
  A small closed sublevel ellipsoid is therefore
  forward invariant and contains no nonconstant
  periodic orbit. All these ellipsoids contain a
  common open neighborhood of the original point.
* One transverse mark on each of the 60 fixed cycles.
  Take a short section on which all nearby fields
  cross in the same strict direction. On a smaller
  section interval one circuit gives a return into
  the original section by continuous dependence and
  transversality. The displacement has strictly
  nonzero derivative throughout the smaller interval
  by hyperbolicity and \(C^1\) continuity, and exactly
  one zero there by persistence. A periodic orbit
  meeting the smaller interval must return to the
  same mark. Otherwise its Jordan curve would meet
  the section between the two marks at least twice,
  with all crossings in the same direction, which
  is impossible. A common open neighborhood of the
  original mark flows to the smaller interval, in
  positive or negative time, by transversality.

Suppose there were extra orbits for a sequence of
quartics tending to the given one. Choose a point on
each such orbit. They have a convergent subsequence by
(1). The forward solution of the fixed field from
the limiting point stays in the image of \(B\) and
outside all the open neighborhoods just described.
Indeed this follows by continuous dependence on each
compact time interval of existence, and remaining in
a compact set gives existence for all positive time.
Its nonempty compact omega-limit set has no equilibrium.
The planar Poincaré–Bendixson theorem therefore makes
it a periodic orbit of the fixed field. Since it lies
in \(K>0\), it must contain one of the excluded marks.
This contradiction proves the assertion.

The compactness argument uses the uniform exclusion
of escape in (1). Individual hyperbolicity of the
60 cycles by itself would only ensure their persistence.
This result does not treat \(K<0\), where there are
saddles, or provide any upper bound for quartics far
from the specified coefficients.
