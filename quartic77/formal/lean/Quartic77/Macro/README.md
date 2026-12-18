# Forty-two cycles on divided central ovals

[Low77.forty_two_images](FortyTwo.lean) indexes distinct hyperbolic limit-cycle images of the specified quartic by a side and one of 21 brackets. The same file exports the cardinal bound **Quartic77.Concrete.clipped_42**. The count is a lower bound.

## From the actual field to the scalar test

The return coordinate on each side of the cut is the nominal energy deficit $h=T-F$. Here $T$ is the wall height at tangency and $F=\log Q+\log K/2789$. The [physical trajectory construction](../Flow/CCPhysical.lean) gives a section and a first return for $2\cdot10^{-37}<h<32$. In [Central.lean](../Flow/Central.lean), the normalized displacement and its derivative each differ by at most $10^{-50000}$ from the same nominal test and derivative on both sides. Every signed bracket gives a fixed point with positive return derivative different from one. Distinct brackets have disjoint interiors. Uniqueness of the section intersection separates the corresponding orbit images on each side. The two sides lie in disjoint regions.

## The 21 brackets

* [SignedTen](../Model/SignedTen.lean) supplies ten intervals with $h\le10^{-4}$. [Twenty](../Flow/Twenty.lean) appends any disjoint signed intervals above this cutoff.
* [FirstFour](FirstFour.lean) uses the log heights $[-30,-10]$, $[-10,-5]$, $\log[0.014,0.018]$ and $\log[0.044,0.0485]$. At these levels the wall and ellipse formulas reduce the value and slope checks to bounds on one coordinate integral. See [Bottom](Bottom.lean) and [LOWBounds](LOWBounds.lean).
* [CertFamily](CertFamily.lean) orders seven more brackets, each of radius $10^{-27}$ in $F$. On the curve, $s$ changes sign at $U=0$ and $Q=Q_{U=0}(1-s^2)$. [TurnIntegral](TurnIntegral.lean) changes variables, [TurnRange](TurnRange.lean) bounds the omitted terms and [TurnSigns](TurnSigns.lean) obtains opposite endpoint signs. For the normalized test $J$ the calculation bounds $|J|\le10^{-35}$ at the center. Over the entire interval, $J+J'/2789$ has constant sign and magnitude at least $10^{-10}$. This controls the change of $e^{2789F}J$ and ensures a nonzero slope where $|J|$ is small.

## Proof dependencies and reproduction

The CC files in [Flow](../Flow) adapt the clipped contour proofs of [Quartic75.Center](../../../../../quartic75/formal/lean/Quartic75/Center). The dynamics, scalar differential equations and geometric estimates shared by both fields are imported from the sibling project. [Flow.Definitions](../Flow/Definitions.lean) and [Flow.Bounds](../Flow/Bounds.lean) instantiate the chart and parameter estimates for the new field. The low-height formulas and logarithm bounds adapt [Quartic75.Low](../../../../../quartic75/formal/lean/Quartic75/Low). The polynomial arithmetic uses [Quartic77.Full.FOPackTrim](../Full/FOPackTrim.lean).

For the intermediate brackets, [PackScore](PackScore.lean) bounds the integral by evaluating a polynomial enclosure on each panel. [PackBatch](PackBatch.lean) combines independently checked panel sums. [CertProbe](CertProbe.lean) proves that these arithmetic checks apply to the contour of the concrete field. The [optional Python generator](../../../../verification/central) proposes the inputs and partitions. Lean checks all rounded inputs and all polynomial errors.

Follow the [project setup](../../README.md), then run the following from the Lean project directory to compile the central result separately.

~~~sh
lake build +Quartic77.Macro.FortyTwo
~~~

The curved-arc arithmetic accounts for most of the computation. The project replay script can limit simultaneous workers. Its audit includes the global theorem.
