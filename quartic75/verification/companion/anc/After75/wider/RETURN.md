# A region with exactly 16 cycles of the specified quartic

Use the [uniform bound on the limiting function](README.md) and
the input of [Paper75](../../Paper75/arxiv/field.tex). Let
\(\delta=10^{-50\,000},\ t=\epsilon=\delta^{1000}\), and let \(o_t\) be
the equilibrium near zero in the auxiliary \((U,W)\) plane. Define
\[
 D_t=o_t+\{w:K(w)>0,\quad f(w)\ge f_\tau+\delta\}.
\]
The conics in this definition are the centered ones. The map of
Paper75 to the polynomial plane is regular on this translated disk.
**Exactly 16 distinct periodic orbits meet its image**. All 16 are
hyperbolic and contained in the image. This leaves the thinner
neighborhood of contact and all regions farther out open to further
cycles. The argument uses the displacement estimates of Paper75,
with extensions below to wider ovals and to the center.
We take all returns counterclockwise, reversing time when necessary.
Time reversal preserves fixed points and reciprocates their multipliers.

For the arithmetic, run both commands of [README.md](README.md)
and the original polynomial check.

    python -I -B ../../Paper75/arxiv/anc/check.py --plane

## Near the equilibrium

We temporarily vary \(t\) as a complex parameter. Write \(\alpha_t\)
for the auxiliary form as a coefficient vector, with \(\sigma=t\gamma\).
We have \(.2<\gamma<1\), and the entries \(u_U,u_W,r_j,s_j\)
of the conic and form corrections have absolute value below \(10^{16}\)
by the polynomial check. The matrix of the linear part of \(\alpha_0\) is
\[
 D=-2\,{\rm diag}(1+\nu p,1+\nu q).
\]
Use the complex Euclidean norm. For \(|w|\le .002,\ |t|\le10^{-30}\),
\(|\alpha_t-\alpha_0|<10^{21}|t|\) when \(t\ne0\).
Indeed \(|L|>.25,\ |Q|,|K|,|K_t|<2\),
the coefficient norms of \(dQ,dK\) are below one, the linear conic
correction and its gradient have norms below \(3\cdot10^{16}\), and
each of \(\omega,\delta\omega,b,T\) has norm below \(10^{18}\).
The difference of the forms is
\[
 t\{P\,dQ+\nu Q\,dP+QK_t\,dL/L-
 \gamma(\omega+t\delta\omega+t b\,dx+tT\,dL/L)\},
\]
where \(K_t=K+tP\). The derivative of this difference on \(|w|\le.001\)
has norm at most \(10^{25}|t|\) by Cauchy's estimate on complex
lines. The derivative of \(\alpha_0-Dw\) has norm below
\(100 |w|^2\) for \(w\ne0\) by differentiating the cubic
\(2(pU^2+qW^2)w+2\nu(U^2+W^2)(pU,qW)\).
Hence \(\|\alpha_t'-D\|<.01\) on the smaller ball.
The map \(w\mapsto w-D^{-1}\alpha_t(w)\) contracts that ball into
itself, giving a holomorphic zero \(o_t\), with
\(|o_t|\le10^{22}|t|\).

With \(v=(\cos\theta,\sin\theta)\) use \(w=o_t+r v\).
For \(|r|\le10^{-4}\), the vector
\(\alpha_t(w)/r\) extends analytically through zero and is
within \(.01\) of \(Dv\), by integration of the derivative.
Thus the counterclockwise equation takes the form
\[
 r'=rN,\qquad N=-\frac{\alpha_t(w)\cdot v_\theta}{\alpha_t(w)\cdot v},
 \qquad |N|<2 .
\]
For any real initial angle and complex initial \(|r|\le10^{-20}\)
the radius stays within \(e^{4\pi}|r|\) through a turn. The relative
change \(C(t,r)=\Delta r/r\) is holomorphic, extends through \(r=0\),
and satisfies \(|C|<10^6\) on this polydisk. For fixed real
\(0<r\le10^{-20}\) its first two coefficients are zero. Its
quadratic coefficient is
\[
 [t^2]C(t,r)=\frac{\gamma M(f(r v)-f_\tau)}{r f_r(r v)} .
\]
Indeed at \(t=0\) the return is the identity and its first variation
vanishes identically. A change of transverse section depending
analytically on \(t\) conjugates the local returns via the flow
between the two sections. In the energy label this conjugacy is
the identity at \(t=0\), so the quadratic displacement coefficient
is unchanged. The change from energy to radius divides this
coefficient by \(f_r\) at \(t=0\). This applies at each fixed positive
radius by transversality and the expansion on ordinary compact
bands in [inner.tex](../../Paper75/arxiv/inner.tex).

Here \(s=f(r v)-f_\tau>.06,\ -f(r v)\ge r^2,\ -4r<f_r(r v)<0\).
The sign certificate gives \(M(s)<-2\pi\,999\,s^8(-f(r v))\).
Thus \([t^2]C>10^{-8}\). Cauchy's estimate in \(t\) bounds
the error in \(C/t^2\) at the specified \(t\) by \(2\cdot10^{96}t\).
There is no fixed point of this return at those radii.

## The other regular marks

Set \(F=-f_\tau\). We now use every
\[
 \delta\le s\le F-10^{-45}.
\]
At real angle \(\theta\) let \(r_*=r_*(\theta,s)>0\) satisfy
\(f(r_*v)=-F+s\). Start at \(o_t+r_*v\) and measure the change
of the starred energy \(F_t=\log Q+\nu\log K_t+t\log L\).
We claim
\[
 \frac{\Delta F_t}{t^2\gamma}=M(s)+R_t(s),\qquad
 |R_t(s)|,\ |R_t'(s)|<\delta
\]
at the specified \(t\). The following modifications of
[mixbound75.tex](../../Paper75/arxiv/mixbound75.tex) prove the claim.

By the bounds there, \(Q>.929,\ K>.077,\ r_*<.267,\ L\ge s\)
at the centered mark on every ray. Since
\(-f\le r_*^2(1/Q+\nu J/K)<2r_*^2\),
we have \(r_*>10^{-23}\) and \(-f_r(r_*v)\ge2 r_*>10^{-23}\).
The low-radius result above covers the missing radii, since
\(-f\ge r_*^2\).

For \(|t|\le\delta^6,\ |r-r_*|\le\delta^2\) evaluate the forms
and energies at \(w=o_t+r v\). The real parts of \(Q,K,K_t,L\)
exceed \(.9,.07,.07,\delta/2\) respectively. The change due
to \(o_t\) has norm at most \(10^{22}\delta^6\) in position.
On the radial disk,
\[
 |F_t(w)-f(r v)|,\quad
 |\partial_r(F_t(w)-f(r v))|<10^{30}\delta^5 .
\]
For example, separately account for the shift in \(f\) using
\(|\nabla f|\le2,\ \|\nabla^2 f\|\le10^5\), for
\(\nu\log(K_t/K)\) using \(|P|,|\nabla P|<3\cdot10^{16}\),
and for \(t\log L\) using \(|\log L|, |1/L|\le 3/\delta\).
The same gradient and Hessian bounds on \(f\) hold along the
shift by direct differentiation. Both \(F_t\) and
\(g_t=\log Q+\nu\log K_t\) have gradient norm below three.

For \(|E|\le\delta^3\) solve \(F_t(w)=-F+s+E\)
on the radial disk by the iteration of Paper75 with constant
denominator \(f_r(r_* v)\). Its contraction factor is at most
\(10^{23}(10^{30}\delta^5+10^5\delta^2)<1/2\) and the step
from the center has size at most
\(10^{23}(\delta^3+10^{30}\delta^5)<\delta^2/2\).
The resulting radius is periodic and holomorphic in \(t,E\).
Its \(E,\theta\) derivatives have absolute values below \(10^{25}\)
by implicit differentiation.

As in that paper, put \(\tau_t=T/(QK_t)\) and use
\[
 (\omega+t\delta\omega+t b\,dx)/(QK_t)-\tau_t\,dg_t
       =n_t\,d\theta+(u_t-\tau_t)\,dE .
\]
On the chart \(|\omega|<10^4,\ |t\delta\omega|<1,\ |T|,|b|<60\)
and \(|1/(QK_t)|<16\), whence \(|n_t|,|u_t|<10^{35}\).
At initial angle \(\theta_0\) vary the nominal label by
\(|\zeta|\le\delta^3/4\), starting at \(o_t+r_*(\theta_0,s+\zeta)v\)
with the radius analytically continued by the same inversion
at \(t=0\). Initially \(|E|<\delta^3/2\).
The exact angular equation \(E'=t\gamma n_t/(1-t\gamma u_t)\)
has right side of modulus at most \(2\cdot10^{35}|t|\).
Thus the solution stays in the chart for a full turn, analytic
in \(t,\zeta\). For real parameters it gives the first return
and stays within \(\delta^2\) of the nominal radius on each ray.

As a function of \(t,\zeta\) the quantity \(\Delta F_t/(t\gamma)\)
is analytic and bounded by \(10^{37}\), by integration of the
angular equation. Its constant term in \(t\) is zero and its
linear coefficient is \(M(s+\zeta)\) for small real \(\zeta\),
by the same section-conjugacy and level-label argument used
at the center. Its Taylor tail from quadratic order, after
division by \(t\), is at most \(2\cdot10^{37}t\delta^{-12}\) at
the specified \(t\). Differentiation at \(\zeta=0\) costs
at most \(4/\delta^3\) by Cauchy's estimate. This proves the claim.

The three intervals of negativity in [README.md](README.md)
give \(M/(2\pi)<-10^{-400}\) for \(2a\le\sqrt s\) in this band.
For \(\sqrt s<2a\), writing \(z=\sqrt s/a-1\), the additional
errors in \(-\Delta F_t/(2\pi t^2\gamma S)\) and its \(z\)
derivative are below \(10^{-6}\) since \(|ds/dz|\le4a^2<1\).
The entire set \(|T_{16}(z)|<.005\) lies in the permitted band.
Indeed \(T_{16}(-1)=1,\ \sup|T_{16}'|\le256\) on \([-1,1]\),
so every point of that set has \(1+z>.003\).
The component argument of [README.md](README.md) now gives
exactly 16 simple zeros of the actual displacement on any
chosen ray. The starred energy is a regular coordinate there.
Indeed its radial derivative is nonzero, so a simple displacement
zero is equivalent to a return multiplier different from one.
Since the multiplier is positive, each resulting orbit is hyperbolic.
Each orbit stays within the translated disk by the radius
bound and \(|\nabla f|<2\), since the marks satisfy
\(s>(.003a)^2>10^{-49}\).

## Why another periodic orbit cannot pass through the disk

On a fixed ray from \(o_t\), the field crosses in one strict
direction up to the boundary radius for \(s=\delta\) and out
to another \(\delta^2\) beyond it. For the smallest radii
this follows from the estimate of \(\alpha_t/r\) near the
equilibrium. At the regular marks, including their radial
\(\delta^2\)-neighborhoods, \(\partial_r F_t<-10^{-24}\).
The difference of \(\alpha_t/(QK_t)\) from \(dF_t\) has
norm below \(10^8 t\) there, since \(t/|L|<1\).
This proves the strict direction using the radial coefficient
of the form. These radial segments stay in \(L>0\).

Suppose a periodic orbit meets the image of the disk. Choose
the ray of a meeting point and use the return just constructed.
If the two marks were different, the image of the segment
between them would meet the same periodic orbit twice, with
all intersections transverse and in the same direction.
This is impossible for a simple closed plane curve, because
successive transverse intersections along a segment alternate
between entering and leaving the enclosed region. The segment
image in the polynomial plane is a regular simple arc and
the chart preserves the relative crossing directions.
Thus the chosen mark is fixed. The orbit is one of the radial
graphs above and meets any common ray exactly once. Counting
on that common ray proves the stated result.
