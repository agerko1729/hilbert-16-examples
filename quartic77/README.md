# A planar quartic vector field with rational coefficients and exactly 77 limit cycles

[Paper](quartic77.pdf) · [arXiv source ZIP](quartic77-arxiv.zip) · [Metadata](paper/metadata.txt) · [TeX source](paper/quartic77.tex) · [Lean theorem](formal/lean/Quartic77/Exact.lean) · [Theorem types and axioms](checks/upper.txt) · [Readability audits](checks/readability.md)

**Lean proves that the field with integer exponent $m=2789$ has exactly 77 limit cycles.** These are all the nonconstant periodic orbit images in the plane. Every one has a hyperbolic first return. The only axioms in the proof are `propext`, `Classical.choice` and `Quot.sound`.

The unconditional theorem `Quartic77.Concrete.exactly_77` counts distinct images. The [ODE formulation](formal/lean/Quartic77/ExactStatement.lean) and `Quartic77.Concrete.exactly_77_solutions` make exhaustion explicit. Every nonconstant periodic solution of the given polynomial field has exactly one of the 77 images. Both polynomials have total degree four.

The implication for the general Hilbert number is $H(4)\ge77$. The exact upper bound here is specific to the integer-exponent field. The paper gives a different Newton-based prescription with **at least** 77 cycles. Its total count remains open. The paper also counts 39 attracting and 38 repelling cycles in each catalog. The stability split and the multiplicity family are outside the scope of the Lean proof. This work was produced with OpenAI Codex and has not been externally peer reviewed.

## Why the count is exact

The [lower bound](formal/lean/Quartic77/Conclusion.lean) gives 77 disjoint hyperbolic orbit images. For the upper bound, [Section 13](paper/global.tex) takes an arbitrary periodic orbit, excludes the chart boundary and both conics, and separates the central orbits at the tangency. [Section 14](paper/uppercentral.tex) bounds the divided and whole central counts by 42 and 20. [Section 15](paper/exterior.tex) places all other orbits on four return sections, with at most 15 distinct images. These upper bounds sum to 77.

See the [Lean guide](formal/lean/README.md) for the dependencies, verification commands and arithmetic data. After obtaining the pinned Mathlib cache, the full local source check from `formal/lean` is

```sh
lake env python replay.py --upper --jobs 2 --out transcript.txt
```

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

## How the cycles are nested

![Nesting and stability of the 77 cycles](paper/configuration.png)

[Proposition 2](paper/nesting.tex) identifies the four nests of the field with exponent 2789. In the [catalog](verification/integer77.csv), each orbit encloses every orbit with the same prefix and a higher number. It encloses no others. For instance UC21 surrounds UC22 through UC41 and is itself surrounded by UC01 through UC20. The shapes and distances on the right are schematic.

The [energy check](verification/nesting.py) certifies the order of the brackets. The paper gives the geometric argument using common transverse rays. The disk inclusions and individual stability sequences are separate from the Lean count theorem.

## Replaying the interval checks

Run the following commands from this directory. The recorded numerical runs used Python 3.13.5 on Linux and python-flint 0.9.0. Assertions must be enabled.

```sh
python -m pip install python-flint==0.9.0
python -I -B verification/export_input.py
python -I -B verification/appendix.py
python -I -B verification/concrete.py
python -I -B verification/nesting.py
python -I -B verification/verify77.py
```

The first two commands after installation check the integer data in the Lean and TeX sources. The two numerical verifiers compare the CSV files with the reconstructed brackets and check signs, slope margins and error bounds. They do not simulate the final trajectories or exclude other periodic orbits.

For additional checks, run `python -I -B verification/raw77.py` to compare two expressions for the ordinary return, or `python -I -B verification/field77.py --test` to test polynomial expansion on sample data. For already evaluated raw parameters, `field77.py` accepts a JSON file with keys `w, p, q, d, m, epsilon, a, raw`. The last two are the eleven pressure coefficients in Section 4 and the six original controls followed by γ. It outputs the 15 coefficient pairs indexed by the powers of X and Z.

## Building the paper

Extract [the ZIP](quartic77-arxiv.zip) into an empty directory. From there run `pdflatex -no-shell-escape -halt-on-error quartic77.tex` three times to resolve the references. The figures are supplied as vector PDFs. Both inputs and catalogs are under `anc/`. The proof and its dependencies remain in the GitHub repository. No Lean build, bibliography processor or network access is needed to typeset the paper with TeX Live.

From `quartic77/`, run `python -I -B paper/package.py --check` to compare the archive and metadata with the source. Omit `--check` to regenerate them. With `pypdf` installed, `python -I -B verification/appendix.py --pdf` checks every digit of the two input tables in `quartic77.pdf`. To recreate the vector figures from the catalog and field inputs, use `python -I -B paper/configuration.py` with ReportLab 4.4.9.

The byline and author metadata are blank in this version. [arXiv requires named authors](https://info.arxiv.org/help/prep.html#authors-required). The source compiles as supplied, but a submission requires confirmed authorship. To add a byline, edit `\byline` in `paper/quartic77.tex`, regenerate the package and rebuild the PDF. The manuscript records the use of OpenAI Codex.
