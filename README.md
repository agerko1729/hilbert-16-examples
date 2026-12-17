# Examples for Hilbert's sixteenth problem

## Two rational quartics with at least 77 hyperbolic limit cycles

[Read the paper](quartic77/quartic77.pdf) · [Browse the 77 brackets](quartic77/verification/integer77.csv) · [Reproduce the checks](quartic77/README.md) · [Inspect the Lean statements](quartic77/checks/lean.txt)

The computer-assisted proof gives at least 77 hyperbolic cycles for each of two explicitly specified rational quartics. Of the 77, 39 attract and 38 repel. The second prescription uses an integer exponent and a rational recurrence. The paper gives no upper bound.

**The Lean count is conditional.** The proofs cover the second field's degree and reference calibration, the tangency models and the count given estimates for the actual returns. The analytic and interval argument for those estimates remains outside Lean. The work was produced with OpenAI Codex and has not been externally peer reviewed.

## A planar quartic vector field with exactly 75 limit cycles

[Read the paper](quartic75/quartic75.pdf) · [Download the arXiv source](quartic75/quartic75-arxiv.zip) · [Browse the 75 cycles](quartic75/cycles.csv) · [Reproduce the proof](quartic75/README.md)

One rational planar polynomial field of degree four has exactly 75 nonconstant periodic orbit images. They are hyperbolic, with 38 attracting and 37 repelling. They form four nests with mutually disjoint interiors of the outermost cycles. The count and arrangement persist in an open coefficient neighborhood. The conclusion for Hilbert's number is $H(4)\ge 75$.

![Four nests of 38, 22, 11 and 4 cycles. Solid rings attract and dashed rings repel.](quartic75/paper/configuration.png)

The left panel locates the four regions in auxiliary coordinates. The rings on the right show containment and forward-time stability schematically. The [catalog](quartic75/cycles.csv) identifies the orbit represented by each ring through an exact bracket on a transverse section.

The [Lean project](quartic75/formal/lean/FULL.txt) covers degree, the lower bound and hyperbolicity. The paper, [analytic notes](quartic75/verification/companion/anc) and interval calculations supply the exact upper bound. See the [verification log](quartic75/checks/verification-log.txt) and [readability audit](quartic75/checks/readability.md) for the checks performed for this release.

The work is primarily AI-generated. The paper discloses the use of OpenAI Codex and the limits of the verification. The work has not been externally peer reviewed.
