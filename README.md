# Examples for Hilbert's sixteenth problem

## Two rational quartics with at least 77 hyperbolic limit cycles

[Read the paper](quartic77/quartic77.pdf) · [Browse the 77 brackets](quartic77/verification/integer77.csv) · [Reproduce the checks](quartic77/README.md) · [Inspect the Lean statements](quartic77/checks/lean.txt)

**[Lean proves that one explicit rational quartic has at least 77 hyperbolic limit cycles](quartic77/formal/lean/Quartic77/Conclusion.lean).** Both components have degree four. The 77 orbit images are pairwise disjoint and isolated. [The statement in terms of the ODE](quartic77/formal/lean/Quartic77/Statement.lean) uses only Mathlib definitions.

The paper gives two prescriptions and a computer-assisted proof for each. Its 77 exhibited cycles include 39 attracting and 38 repelling ones. Lean covers the second field, with integer exponent 2789. **The total count is unknown.** Neither proof rules out a 78th cycle. This work was produced with OpenAI Codex and has not been externally peer reviewed.

## A planar quartic vector field with exactly 75 limit cycles

[Read the paper](quartic75/quartic75.pdf) · [Download the arXiv source](quartic75/quartic75-arxiv.zip) · [Browse the 75 cycles](quartic75/cycles.csv) · [Reproduce the proof](quartic75/README.md)

One rational planar polynomial field of degree four has exactly 75 nonconstant periodic orbit images. They are hyperbolic, with 38 attracting and 37 repelling. They form four nests with mutually disjoint interiors of the outermost cycles. The count and arrangement persist in an open coefficient neighborhood. The conclusion for Hilbert's number is $H(4)\ge 75$.

![Four nests of 38, 22, 11 and 4 cycles. Solid rings attract and dashed rings repel.](quartic75/paper/configuration.png)

The left panel locates the four regions in auxiliary coordinates. The rings on the right show containment and forward-time stability schematically. The [catalog](quartic75/cycles.csv) identifies the orbit represented by each ring through an exact bracket on a transverse section.

The [Lean project](quartic75/formal/lean/FULL.txt) covers degree, the lower bound and hyperbolicity. The paper, [analytic notes](quartic75/verification/companion/anc) and interval calculations supply the exact upper bound. See the [verification log](quartic75/checks/verification-log.txt) and [readability audit](quartic75/checks/readability.md) for the checks performed for this release.

The work is primarily AI-generated. The paper discloses the use of OpenAI Codex and the limits of the verification. The work has not been externally peer reviewed.
