# Three adversarial readings of the 77-cycle manuscript

Three separate Codex reviewers started from the manuscript at [0f67b92](https://github.com/agerko1729/hilbert-16-examples/tree/0f67b928163ee338347c881601d913cbd70768b2/quartic77). Each tried to break a different part of the exposition. They reported objections before revising the relevant sections. A second pass covered the new introduction, the section choices, nesting, and the typeset result. These were internal AI reviews. No external referee or independent human validation is implied.

## 1. Can a reader reconstruct how the cycles arise?

- The first page of the construction introduced the polynomial controls before explaining the cut or how to detect a closed orbit. [Section 1](../paper/core77.tex) now starts with the geometry, gives a numbered formula for the polynomial field and derives the energy displacement. Figures 1 and 2 distinguish the four nests from the limiting ovals.
- The text skipped the reason that prescribing coefficients on the divided side controls odd powers on the whole side. Sections 2–3 now exhibit the coefficient identity, its sign and the two scales that give nine pairs and one pair. [Section 4](../paper/numeric20.tex) accounts for the 21 coordinates and the reduced system. [Section 5](../paper/macro20.tex) distinguishes a scalar zero from a pair of orbits.
- Merely drawing four disjoint groups would not prove containment. [Section 16](../paper/nesting.tex) uses common interior points, transverse crossings and energy order. The [new check](../verification/nesting.py) compares all 73 successive pairs of catalog brackets. The diagram preserves the two adjacent attracting cycles LB03 and LB04.
- A divided central orbit crosses the line through the contact point again very near the cut. Section 10.3 now restricts the section to the correct part of that line. Section 16 explains why the endpoints of the exterior rays miss all the cycles.

## 2. Could an orbit escape the upper bound?

- Finding 77 zeros does not exclude solutions that miss the chosen sections. [Section 13](../paper/global.tex) begins with an arbitrary nonconstant periodic solution, treats the chart boundary and both conics, and isolates the tangency case. The bounds apply before isolation or hyperbolicity is known.
- The argument had changed from height to deficit without explaining the sign convention or the section on which an orbit closes. [Section 14](../paper/uppercentral.tex) gives the stretched coordinates and the capture and uniqueness steps. It distinguishes signs over the gaps from slope estimates at zeros.
- A reference height need not equal the launch height of a return. [Section 15](../paper/exterior.tex) separates these and explains why the tests are repeated at the actual launch height. It assigns all exterior images to four families with a total bound of 15.
- The long uniform inequalities are formal results. The exposition now points to the source files that prove them. The reader still needs the Lean project to check the full upper bound.

## 3. Which field and which theorem can be reproduced?

- The earlier §11 appeared to finish the exact-count theorem after establishing only the lower bound. [Section 11](../paper/integer.tex) now closes just that bound. The opening theorem and reading guide distinguish the field with exponent 2789, the Newton field and the family with prescribed multiplicities.
- Copying the parameter tables verbatim would define the wrong field. The first page and §11 identify the three replacements and the conversion of normalized controls. Appendix A belongs to the Newton recipe, Appendix B to the field with the exact count.
- The scalar section parameters, individual catalog labels and abstract Lean images had been too easy to conflate. [Section 12](../paper/formal.tex) states which Lean results express exhaustion, isolation and hyperbolicity. [Section 17](../paper/verification.tex) distinguishes an audit of compiled objects from a source rebuild and identifies the sibling Lean dependency.

## Scope after revision

The exact upper bound applies to one field. For quartics in general the conclusion is $H(4)\ge77$. The formal theorem does not assert the nesting, individual attracting or repelling signs, or the separate multiplicity result. The Newton field has a lower bound of 77. The source includes exact recipes. The expanded integers and numerical trajectories are not supplied.

See the [release checks](release.md) for the typesetting and reproduction tests and the [Lean verification record](exact.md) for the earlier source and kernel checks.
