# Rational planar quartics with at least 77 hyperbolic limit cycles

[Paper](quartic77.pdf) · [TeX source](paper/quartic77.tex) · [Lean statements](formal/lean/Audit.lean) · [Verification logs](checks)

**Lean proves that one explicit rational quartic has at least 77 distinct hyperbolic limit cycles.** The [theorems](formal/lean/Quartic77/Conclusion.lean) have no hypotheses. They give 77 pairwise disjoint orbit images and count each image once. Both polynomials have total degree four. See the [statement in terms of the ODE](formal/lean/Quartic77/Statement.lean), [Lean guide](formal/lean/README.md) and [theorem types and axioms](checks/lean.txt).

The paper gives a separate analytic and interval argument for each of two quartics. The integer-exponent field in Section 11 is the one proved in Lean. Of the 77 cycles exhibited in each catalog, 39 attract and 38 repel. This stability split and the construction of multiple cycles are outside the Lean proof.

**Is the total exactly 77?** No upper bound is proved for either field. The local arguments find isolated orbits in separated regions. They do not cover all possible periodic orbits. This work was produced with OpenAI Codex and has not been externally peer reviewed.

For the second field, [Section 13](paper/global.tex) gives constraints on any nonconstant periodic orbit. Its image stays on one side of the chart boundary, and its lift lies in the disk of squared radius 3. A straight section with crossings all transverse in the same direction contains at most one point of the lifted orbit. The variation of the two coordinates sums to at most 48 in one traversal. Every orbit also stays strictly between the conics or inside the ellipse, with $Q>10^{-13}$ and $|K|>10^{-36002}$. It also proves that every orbit inside the ellipse avoids the band $|E_0-f_\tau|\le 3\cdot 10^{-4000}$ at the central tangency. See the [separate Lean audit](formal/lean/UpperAudit.lean) and its [transcript](checks/upper.txt).

**Exact exterior count.** [Lean proves](formal/lean/Quartic77/Upper/Detect/Conclusion.lean) that the integer-exponent field has exactly 15 nonconstant periodic images meeting the exterior of the ellipse. All 15 are hyperbolic limit cycles. The [exterior proof guide](verification/exterior/PROOF.md) explains the orbit classification and the four exhaustive return tests.

## Two explicit examples

| Coefficient prescription | Inputs | All 77 cycle brackets |
| --- | --- | --- |
| Section 11 and Appendix B, integer exponent 2789 | [24 integers](verification/input.json) | [integer77.csv](verification/integer77.csv) |
| Section 6.1 and Appendix A, 48 Newton steps | [Decimal seeds](verification/center.json) | [cycles77.csv](verification/cycles77.csv) |

Both use the polynomial formula in Section 1 and the change of controls in Section 4.3. Their coefficients are defined by finite expressions. We have not expanded the resulting large integers.

For the integer example, divide the inputs by $10^{410}$. Solve two linear equations for $p,q$ and use the rational moment recurrence to compute $t_0$ exactly. These three replacements are necessary. Here $\lambda=10^{-16}$, $\rho=-10^{-30000}$ and $\epsilon=10^{-125000000}$. See [the Lean definition](formal/lean/Quartic77/Concrete.lean) or [the ball arithmetic evaluation](verification/params.py).

For the other example, the seed alone is insufficient. Section 6.1 fixes $\lambda=10^{-1000000}$ and $\epsilon=10^{-10000000000}$. The proof bounds the 48 steps and rounding analytically. The scripts do not perform these steps to millions of digits.

Sections 1–5 also give a separate family. It realizes arbitrary partitions of 20 into cycle multiplicities with 57 further hyperbolic cycles.

## Where two more cycles appear

Compared with the [75-cycle construction](../quartic75/README.md), the number of whole central cycles goes from 16 to 20 and the number of central pairs goes from 22 to 21. The other 15 cycles come from the region between the conics.

| Section | Cycles |
| --- | ---: |
| Whole central ovals near tangency | 20 |
| Divided central ovals near tangency | 2 × 10 |
| Other divided central ovals | 2 × 11 |
| Divided annular contours | 2 × 3 |
| Outer peaks | 1 + 8 |
| Total | **77** |

In the CSV files the bounds are exact strings. Read each row as an open interval in the named coordinate. U and L indicate the sign of Z. C and B indicate the central region and the region between the conics. Section 10.3 gives the change of coordinates and the forward-time stability rule.

## Replaying the interval checks

Run the following commands from this directory. The recorded numerical runs used Python 3.13.5 on Linux and python-flint 0.9.0. Assertions must be enabled.

```sh
python -m pip install python-flint==0.9.0
python -I -B verification/export_input.py
python -I -B verification/appendix.py
python -I -B verification/concrete.py
python -I -B verification/verify77.py
```

The first two commands after installation check the integer data in the Lean and TeX sources. The two numerical verifiers compare the CSV files with the reconstructed brackets and check signs, slope margins and error bounds. They do not simulate the final trajectories or exclude other periodic orbits.

For additional checks, run `python -I -B verification/raw77.py` to compare two expressions for the ordinary return, or `python -I -B verification/field77.py --test` to test polynomial expansion on sample data. For already evaluated raw parameters, `field77.py` accepts a JSON file with keys `w, p, q, d, m, epsilon, a, raw`. The last two are the eleven pressure coefficients in Section 4 and the six original controls followed by γ. It outputs the 15 coefficient pairs indexed by the powers of X and Z.

Build the paper with `tectonic --outdir . paper/quartic77.tex`. With `pypdf` installed, `python -I -B verification/appendix.py --pdf` compares every digit of both input tables with the typeset PDF.
