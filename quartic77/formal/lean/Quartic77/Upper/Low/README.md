# Exterior contours near the saddle

[Exclusion.lean](Exclusion.lean) proves bounds for the whole-oval integral $N$ and the two minor integrals $M_-$ and $M_+$. The signs and integration directions are those of [Minor.lean](../Exterior/Minor.lean). If $F\ge-5.541$ and $e^F\le0.04818$, each single term and each two-term sum has absolute value greater than one. For $e^F\le0.013$ the same conclusion holds for $S=N+M_-+M_+$.

## Cancellation between the three terms

The two contacts on each side have different distances from the ellipse. [Sites.lean](Sites.lean) and [Ends.lean](Ends.lean) locate them. [Composite.lean](Composite.lean) rewrites $S$ as a sum of wall terms, reference integrals on the ellipse and integrals of the differences of the radicals. [Reference.lean](Reference.lean) and [Shift.lean](Shift.lean) bound the *sum* of the two large reference terms by moving their endpoints to the ellipse. The combined error after normalization is at most 1001.

For $e^F\le0.013$, both outer contacts have $Q$ below the lower zero of the ellipse radical. The signed tails are then nonpositive. [Mass.lean](Mass.lean) uses the primitive of the $W$ density from [Macro](../../Macro/EllipseMass.lean) to bound the negative contribution away from the turn. [Total.lean](Total.lean) concludes $S\le-2$ on this interval and $|S|\le10^{11}$ on the entire band. [Right.lean](Right.lean) uses linear bounds for the radicals to show $M_+\le-10^{12}$. [Compare.lean](Compare.lean) then gives $N\le 2M_+$. These estimates suffice for all the proper subsets.

## Periodic orbits outside the ellipse

[Saddle.lean](Saddle.lean) proves that every exterior orbit satisfying the height estimates must approach the strip or the $U=0$ axis. Write $g=K+pQ/m$. At an extremum of $W(g+\eta)$ outside the strip and away from the axis, the quantity

$$
g^2+\eta g+2(q-p)(-K+pQ/m^2)W^2
$$

is small. The coefficient of $W^2$ has a strictly positive lower bound. Bounding both extrema for $\eta=0$ and $\eta=10^{-115}$ and subtracting the two functions would confine the orbit to one saddle box. The saddle exclusion in [PeakGap.lean](../Detect/PeakGap.lean) rules this out.

[Thresholds.lean](Thresholds.lean) proves that both cuts are active when $e^F\le0.04818$, and that $W$ stays away from zero when $e^F>0.013$. In the latter range, suppose the orbit avoids $U=0$. Then [Motion.lean](Motion.lean) puts both extrema of $Q$ inside the strip. If the cut were inactive or too short, all approaches to the strip would be near the same stationary wall point. The small variation of $Q$ would then confine the rest of the orbit to the same box by the energy estimate and the fixed signs of $U,W$. [Width.lean](Width.lean) concludes that the orbit traverses the cut and its contacts have separation at least $10^{-10000}$.

The main targets can be checked from the Lean package directory with the repository dependencies prepared.

~~~sh
lake build Quartic77.Upper.Low.Exclusion Quartic77.Upper.Low.Saddle Quartic77.Upper.Low.Width
~~~
