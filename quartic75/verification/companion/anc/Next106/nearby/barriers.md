# Uniform confinement and the exterior count on a neighborhood

Take the coefficient space of pairs of real polynomials of total
degree at most four, with its ordinary Euclidean topology. For the
fixed field of [Paper75](../../Paper75/arxiv/field.tex) we keep
\(\epsilon,\sigma\), the coordinates, and the shifted quadratic
\(K^*\) fixed. All sufficiently close fields have the same
clearance bounds as the fixed field. They also have exactly 15
periodic orbit images between the conics. No numerical size of
the neighborhood is asserted.

## Arbitrary planar perturbations

Let \(P(X,Z),N(X,Z)\) be the changes to the two components.
Write \(\bar P=L^4P(x/L,1/L)\) and \(\bar N=L^4N(x/L,1/L)\).
These are polynomials of degree at most four in \(x,L\).
Since \(dL=dy\), the change to the orbital form is exactly

\[
             -\bar N\,dx+(x\bar N-\bar P)dL/L .
\]

Its value on \(V=(x,L)\) in the \(x,y\) axes is \(-\bar P\).
Decompose \(x\bar N-\bar P=H_0(x)+L H_1(x,L)\) by restriction
to the cut. The changes can equivalently be made by replacing
\(\omega_1,T\) by \(\omega_1+u,T+\epsilon v\), where

\[
     u=(\bar N\,dx-H_1\,dy)/(\sigma\epsilon),\qquad
     v=-H_0/(\sigma\epsilon^2).
\]
Their degrees are at most four and five, respectively. Both changes
tend to zero in coefficient norm with the physical perturbation,
since the two parameters are fixed positive real numbers.
The very small scales in these formulas explain why this argument
alone need not give a useful numerical neighborhood. Multiplying
the new auxiliary form by \(L\) still gives components of degree
at most five. All identities using \(T\) use its perturbed value
unless a fixed test is explicitly indicated.

## Clearance

In [the barrier proof](../../After75/escape/barrier.tex) the only
unbounded-radius test is the lower bound for \(D=\alpha(V)\).
The original proof gives \(D>.029r^4\) at \(r\ge1\), with
\(r^2=x^2+y^2\). The change \(-\bar P\) is \(o(1)r^4\) uniformly
there by the degree bound and \(|L|\le1.3r\). Thus \(D>.02r^4\)
still holds and the estimate at \(Z=0\) still follows by continuity.
On the barrier boundary the strict bounds for \(|T|,|\rho|\)
remain valid, where \(\rho=\omega+\epsilon(\omega_1+u+b\,dx)\).
The term \(\epsilon L H B_x\) in the boundary estimate retains
the same sign for \(|X|\ge1\) since \(H=QK^*-\sigma(T+\epsilon v)\)
remains positive there by the explicit bounds for \(Q,K^*\).
Here \(T\) in this displayed expression denotes the original input.
The length estimate still holds by the preceding degree bound.

The [clearance proof](../../After75/escape/clearance.tex)
uses finitely many strict inequalities for the input functions
on \(r\le1.001\). The same upper bounds on \(T,T'\), \(\rho\),
\(\rho-\omega\), \(H\), and \(H-QK\) continue to hold by their
strict uniform margins and continuity. For example
\(|\rho-\omega|<2\cdot10^{18}\epsilon\) persists for small
coefficient norm of \(u\). The shifted conic, cut, geometry, coefficient
bounds for \(\omega\), and the bounds involving only \(Q\) and
\(K\) are unchanged. The exact product-rule identity for \(dJ\)
requires no special form of \(\rho,T\). Thus the small-height
contradiction in that proof, including the normal-speed and
traversal estimates, applies with the same constants.

In particular take the modified reference form
\(R_0=Q^{m-1}\omega-\nu d(Q^{m-1}(T+\epsilon v))\)
with original \(T\). Its exterior derivative is unchanged.
The two ellipse integrals are still opposite because the change
is exact on the ellipse. By continuity on the two fixed arcs
their magnitudes still exceed \(10^{-16100}\), which is the
strict lower bound used for the contradiction. The traversal
error uses the new bound on \(\rho-\omega\) and remains unchanged.
This proves uniform clearance, including \(|L|>10^{-25/\epsilon}\)
and \(|K|,e^{mE}>10^{-17802}\) on every nearby periodic orbit.

## Negative side of the ellipse

Use the original \(\psi,f,E\) and the perturbed smooth form
\(\Theta'\) in \(dE=\sigma\Theta'\). On the compact set
\(r\le1.001,\ Q\ge\lambda/30,\ -K\ge\lambda/30\),
\(\lambda=10^{-20000}\), the denominators remain nonzero.
There \(\Theta'\) converges to the original \(\Theta\) in
\(C^1\). Use \(2\epsilon\lambda^{-15}\) for the error
\(\|\Theta'-\psi\|_{C^1}+\|f^*-f\|_{C^2}\) on the
neighborhoods where the [area argument](../global/area.md)
used \(\epsilon\lambda^{-15}\). All subsequent strict estimates
there still hold. In particular the axial and wall localization,
index signs, collapse exclusions and the area error below
\(10^{-1000000}\) hold for any nearby periodic image.
The symmetric difference estimate uses the same \(f\).
Hence **the original** contour test has such a small value
at the actual section mark of every nearby negative orbit.
The [original exclusions](../global/rest/README.md) and
[lower major bound](../global/major/major.txt) confine each
mark to one of the fifteen original closed energy intervals.
At fixed energy the point of intersection is precisely the same
as the original mark. Indeed \(E\) and \(f\) have not changed,
and the distance estimate \(<(10^{-50\,000})^{10}\) in area.md
still identifies the unique continued mark on the ray.

On each interval the fixed field has a transverse return to
the ray and only one fixed point, simple and internal.
At each individual mark the return segment is compact in
\(L\ne0\) and finite in time. Continuous dependence and
transversality give a continuation of the hit, smooth in
the mark and the field, for a neighborhood of the mark.
The return may use reversed time. A periodic orbit of a
sufficiently close field meeting such a neighborhood must fix
this continued hit, since the ray still meets the orbit only once.
If additional nearby orbits existed on a sequence converging to
the fixed field, take a subsequence of their marks converging
in one closed interval. The continuation at the limiting
mark fixes that mark by continuity. The implicit function
theorem there leaves only the known hyperbolic continuation,
a contradiction. The fifteen orbits themselves persist by
hyperbolicity and remain in the same regions. This proves
the exterior assertion.
