# Upper bound in the divided central region

[Conclusion.lean](Conclusion.lean) proves that at most 42 distinct periodic orbit images meet the part of the ellipse where the auxiliary height is below $T-2\cdot10^{-4000}$. The precise set is defined in [Classification.lean](Classification.lean). With the repository dependencies prepared, run this command from the Lean package directory.

~~~sh
lake build Quartic77.Upper.Chord.Conclusion
~~~

This target uses the field and dynamics from the lower bound. It also uses the general line and segment results from [Upper/Full](../Full) and the polynomial arithmetic from [Upper/Exterior](../Exterior). The data can be regenerated with the optional [Python program](../../../../../verification/central/upper/README.md).

## Capturing periodic orbits

[Access.lean](Access.lean) and [AccessPolar.lean](AccessPolar.lean) put each point of interest in a stretched polar chart. The files beginning with B and the name of a central flow module adapt the corresponding [Flow/CC](../../Flow) proofs to a lower launch endpoint $2\cdot10^{-4037}$. They retain the original field, wall stretch, form and nominal chord integral. The radius threshold changes to $10^{-4042}$.

[Launch.lean](Launch.lean) uses continuity in the initial height and a small bound on the drift to find a trajectory through the given point. Uniqueness of solutions puts both ends of the trajectory on the orbit. A connected transverse section meets a periodic orbit in at most one point. The launch is therefore a fixed point. [Small.lean](Small.lean) bounds the nominal integral from below by $10^{-8310}$ in the gap between $10^{-4000}$ and $2\cdot10^{-37}$. This exceeds the error in the return comparison. [Capture.lean](Capture.lean) concludes that the orbit meets a fixed mark of the original section.

## Counting fixed points

Write $h$ for the launch deficit, $F=T-h$ and $D_j(F)$ for the normalized displacement on side $j$. [Count.lean](Count.lean) bounds the number of fixed points by 21 on either side.

| Region | Bound per side | Argument |
|---|---:|---|
| $h\le 9/10000$ | 10 | [ContactCount.lean](ContactCount.lean) locates near-zeros within the ten short brackets. [WSign.lean](WSign.lean) extends the positive sign up to $9/10000$. |
| $F\le\log(0.0485)$ | 4 | [LowCount.lean](LowCount.lean) excludes the gaps and uses uniqueness in the four remaining intervals. |
| Remaining heights | 7 | [Layout.lean](Layout.lean) counts zeros between eight changes of sign of a weighted derivative. |

In the middle region use $Y_j(F)=e^{2789F}D_j(F)$. The quantity $e^{-2789F}Y'_j(F)/2789$ differs from $J(F)+J'(F)/2789$ by at most $2\cdot10^{-50000}$, where $J$ is the nominal chord test. The latter sum removes the large reference integral. Its signs are certified as functions of the right contact abscissa, which decreases as $F$ increases.

[Guard.lean](Guard.lean) bounds the propagation of the error in the contour identity $KQ^{2789}=e^{2789F}$. The two conic relations and the primitive derivatives admit polynomial residual bounds. [ArcEnvelope.lean](ArcEnvelope.lean) sums the resulting errors over the panels of a contour. [ArcScore.lean](ArcScore.lean) checks signed polynomial bounds via Bernstein coefficients. [TailCover.lean](TailCover.lean) uses elementary one-variable bounds near the right pole.

The derivative need not have a unique zero in an interval where its sign changes. [Reserve.lean](Reserve.lean) compares its largest possible adverse contribution there with a strictly larger contribution on a preceding interval. This excludes zeros of the return throughout each such interval. On the seven intervening intervals the weighted return is strictly monotone. The signs at the ends exclude the first and last monotone pieces.

## Quantitative details

Let $P_j(h)$ be the return in the deficit coordinate. Then $D_j(F)=(P_j(T-F)-(T-F))/\sigma$. On the original launch interval $2\cdot10^{-37}<h<32$, [Compare.lean](Compare.lean) controls both $D_j-J$ and $D_j'-J'$ by $10^{-50000}$ in absolute value. Thus two fixed points in a bracket would force the nominal derivative to have absolute value at most $10^{-50000}$ somewhere between them.

### Short chords

Put $s=\sqrt h$. For $s\le10^{-16}/40$, the wall trace of the polynomial primitive factors as $(x-\xi)$ times a function bounded above by $-10^{-305}$. The derivative of $J(T-h)$ with respect to $h$ is at least $2h\cdot10^{-310}$. Integration from zero gives $J(T-h)\ge h^2\cdot10^{-310}$.

For $10^{-16}/40\le s\le3.3\cdot10^{-16}$, [Inner.lean](Inner.lean) checks the gaps on the scale $z=10^{16}s$. The nine permitted intervals have $4200z$ between $n$ and $n+24$ for

$$
n\in\{240,502,840,1286,1884,2734,4070,6590,13790\}.
$$

In the gaps the absolute value of $10^{352}J(T-h)$ is at least $10^{-7}$. [Segments.lean](Segments.lean) and [Outer.lean](Outer.lean) rule out the interval between the inner and outer scales and allow only $0.89\le10^8s\le0.91$ on the outer scale. From $s=0.99\cdot10^{-8}$ to $s=0.03$, a polynomial primitive of weighted degree 74 bounds the derivative with respect to $h$ from below by zero, so the positive sign persists. The slope tests from [Model/Ten.lean](../../Model/Ten.lean) give uniqueness in all ten windows.

### Low energies

If $F\le-30$, [Far.lean](Far.lean) shows $J(F)\le-1$ by differentiating $e^{2789F}(J(F)+1)$ and using the sign at $-30$. The next four possible locations are

$$
[-30,-10],\quad [-10,-5],\quad
[\log 0.014,\log 0.018],\quad [\log 0.044,\log 0.0485].
$$

On the first two intervals write $R(F)<0$ for the normalized reference pressure, an increasing function proportional to $e^{-2789F}$. [Bottom.lean](../../Macro/Bottom.lean) gives

$$
-1046000\le J(F)+185764F-R(F)\le-1045000,
\qquad -71\le J'(F)/2789+R(F)\le-62.
$$

At any return zero in the first interval, $R$ must therefore be very negative. The derivative bound then stays positive from the left endpoint to that zero. On the second interval $|R|$ is small and the derivative is negative. The corresponding derivative estimates for the third and fourth intervals are positive and negative respectively. [Unique.lean](Unique.lean) proves uniqueness on each interval. [LowCount.lean](LowCount.lean) uses the negative sign from $-5$ to $\log 0.014$ and the positive sign from $\log 0.018$ to $\log 0.044$.

### Certificates for the weighted derivative

Put $m=2789$ and $S=J+J'/m$. The 46 successive right-contact intervals run from $117436/2^{22}$ to $3791651/2^{22}$. The last elementary sign estimate continues to $1$. Each numerical interval has its own chain of contour panels. The 1,089 panels are recorded in 202 Lean files. There are 46 additional files for checking the joins, wall terms and endpoint locations, and 46 for the final sign inequalities.

On each panel of the chain, all polynomials have two independent arguments in $[-1,1]$. The first argument parametrizes the right contact affinely. The second parametrizes progress from right to left along the contour. Write $z,k,X_i,I_i$ for the candidates for $Q,K$, the two coordinates and their two mass primitives. Use $i=U,W$, $C_U=q$, $C_W=p$, $d_U=p-q$, $d_W=q-p$ and denote the derivative in the second argument by a dot. For $\tau=2^{-b}$, [ArcPacket.lean](ArcPacket.lean) verifies

$$
\begin{aligned}
|z\dot k+m k\dot z|&\le \tau, & g z+4m\dot z&\ge0,\\
|C_i z-k-(C_i-1+d_i X_i^2)|&\le \tau,\\
|z(C_i z+m k)\dot I_i-H_i(z)\dot X_i|&\le10^6\tau.
\end{aligned}
$$

Here $g$ is a nonnegative integer chosen per panel. The common denominator of the coefficient polynomials is $2^n$, with $100\le n\le184$ and $60\le b\le142$. In the notation of [Far.lean](Far.lean), the wall function is the cut primitive minus $(\mathrm{Data.g})/Q$. The estimate of $S$ subtracts its value at the left contact from that at the right contact, then adds the sum of $I_W(1)-I_W(-1)-I_U(1)+I_U(-1)$ over the panels.

If the entering mismatch in $k=e^{mF}/z^m$ is at most $a$, comparison with $(a+25\tau(t+1))e^{g(t+1)/4}$ bounds the mismatch by $(a+50\tau)2^g$ on the panel $-1\le t\le1$. To account also for the conic residual, start at $B=1$ and apply $B\gets(B+50)2^g+1$ in panel order. Write $B$ for the last bound and $N$ for the number of panels in this interval. The error deducted from the signed estimate of $S$ is

$$
2^{-b}\left(4rBN+3\cdot10^6(300002+2B)+10^{10}\right),
$$

where $r=10^7$ for panels with certified $z\ge0.7$, and $r=10^{13}$ for the general bound $z\ge0.04$. The lower bound is chosen once per chain. The second term includes the correction to the unknown left contact. The polynomial inequality after deducting this error is certified on the whole indicated interval, including its endpoints.

### The eight sign changes

Here are the relevant right-contact coordinates from [Layout.lean](Layout.lean), multiplied by $2^{22}$. The sign is for $S$ on the monotone interval immediately preceding $[l,r]$ in order of increasing abscissa. The reference interval $[t,u]$ lies inside that monotone interval.

| Sign | $t$ | $u$ | $l$ | $r$ |
|---|---:|---:|---:|---:|
| $-$ | 276390 | 276420 | 276444 | 276456 |
| $+$ | 549245 | 549275 | 549299 | 549311 |
| $-$ | 578442 | 578472 | 578496 | 578508 |
| $+$ | 638571 | 638666 | 638742 | 638780 |
| $-$ | 757788 | 758048 | 758256 | 758360 |
| $+$ | 994343 | 994373 | 994397 | 994409 |
| $-$ | 1514940 | 1514970 | 1514994 | 1515006 |
| $+$ | 2805327 | 2805357 | 2805381 | 2805393 |

For a row with sign $\alpha\in\{-1,1\}$, the certificates give $10^{36}\alpha S\ge2$ throughout the monotone interval. The bound is at least $2v$ on $[t,u]$ and at least $-v$ on $[l,r]$ for a row-specific integer $v\ge3$. The return comparison costs at most one unit on this scale. The length in **height** of $[t,u]$ is at least that of $[l,r]$, and the factor $m e^{mF}$ is larger on $[t,u]$. Thus the signed change of $Y_j$ on $[t,u]$ strictly dominates any reversal of that change on $[l,r]$. [Stations.lean](Stations.lean) supplies the starting sign from $h=9/10000$ for the first row and from the corresponding lower-bound bracket for each later row. The final negative derivative interval ends at $F=\log 0.0485$, where $D_j<0$.
