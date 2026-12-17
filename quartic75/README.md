# The 75-cycle quartic

[Paper](quartic75.pdf) · [arXiv source ZIP](quartic75-arxiv.zip) · [LaTeX](paper/main.tex) · [Exact rational inputs](formal/coefficients.json) · [Cycle catalog](cycles.csv)

The proof is for the single field in equation (2.1) at $\epsilon=10^{-50\,000\,000}$. It gives exactly 75 nonconstant periodic orbit images for this example, and $H(4)\ge 75$. Its global upper bound uses the written estimates and interval arithmetic. A separate Lean formalization gives a lower bound for the same field.

## Read the field and its orbits

Read the decimal strings in [coefficients.json](formal/coefficients.json) as exact rationals. In the expanded [monomial table](verification/main/anc/monomials.txt), each row contributes $(a_0+a_1\epsilon+a_2\epsilon^2)X^iZ^j$ to the indicated component. Machine precision loses essential cancellations. The input hash, including its original line endings, is

    03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c

The prefix of each ID in [cycles.csv](cycles.csv) names a nest.

| Prefix | Region in the auxiliary plane | Outer group | Inner group | Total |
|---|---|---:|---:|---:|
| UC | Above the cut, inside the ellipse | 22 clipped | 16 uncut | 38 |
| LC | Below the cut, inside the ellipse | 22 clipped | – | 22 |
| UB | Above the cut, between the conics | 3 annular | 1 uncut | 4 |
| LB | Below the cut, between the conics | 3 annular | 8 clipped | 11 |

The outermost cycle has rank 1 and an empty parent ID. Every other parent ID names the immediately enclosing cycle. The four marking rays are given in Section 18. Use the upward vertical from $(x_\tau,0)$ for all 38 upper central cycles.

The bracket endpoints are **exact decimal strings**. Some brackets have width $2\cdot10^{-100}$. In terms of initial section energy $F=E$, the coordinates are

| Column value | Definition |
|---|---|
| t | $e^F$ |
| j | $mF+\log(m/(qA^{m+1}))$, where $A=1-1/q$ |
| v | $\sqrt{f_\tau-F}$ |
| v/a_* | $v/a_\ast$, using the ordinary_scale entry of the input |
| z | $\sqrt{F-f_\tau}/a_\ast-1$ |

The columns **lo** and **hi** are in increasing coordinate order. Energy increases inward. For $v$ and $v/a_\ast$ the smaller endpoint is therefore the inner one. The two sign columns give final minus initial energy on a counterclockwise return in the auxiliary plane. That direction is backward in time inside the ellipse and forward between the conics. Stability always refers to forward time. In particular, LB03 and LB04 both attract. They belong to different groups on opposite sides of the saddle level.

## Check the distribution

Start in this directory. Use Python 3.10 or later and keep assertions enabled. The first two commands use only the standard library.

    python -I -B check_release.py
    python -I -B cycles.py

The first command checks the file hashes and the contents of the source ZIP. The second compares the catalog with the slope tables. Add --write to the second command to regenerate the catalog. Neither command replaces the numerical proof.

### Interval arithmetic

Install python-flint 0.9.0 into a fresh Python environment. Use that environment for each command.

    python -m pip install python-flint==0.9.0
    cd verification/companion/anc
    python -I -B check_all.py --parallel

Expect **14 full commands passed**. Omit --parallel for serial execution. The --smoke option checks only a sample. The full run covers the 75 existence brackets, the exclusion estimates and both interpolation ranges. Section 20 of the paper locates the analytic proof files. No run of these programs by itself proves the analytic estimates.

### Lean

See [formal/lean/FULL.txt](formal/lean/FULL.txt) for the pinned Lean 4.30.0 and mathlib versions, build commands, memory considerations and axiom check. The 1,413 source files include the final proposed tables. The [theorem statements](formal/lean/Quartic75/Full/FOSeventyFive.lean) establish 75 pairwise disjoint hyperbolic limit cycles. A fresh build can take several hours.

The [release log](checks/verification-log.txt) records the numerical rerun, independent comparisons and reconstruction of all Lean sources. The [kernel audit](checks/prior-lean-audit.txt) is the earlier supplied audit. The kernel was not rerun for this release. Lean does not establish the global upper bound, the four-nest configuration or persistence of the count.

## Build the paper

From paper/ run pdfLaTeX on main.tex until the references settle, normally twice. Only main.tex and the two PDF figures are required. The manifest excludes local build products.

    pdflatex -no-shell-escape -halt-on-error main.tex
    pdflatex -no-shell-escape -halt-on-error main.tex

From this directory, run the following with a new output directory to recreate the two source packages.

    python -I -B package.py packages

The manuscript and both figures are identical in the two packages. The arXiv ZIP has the numerical verifier, analytic notes and exact inputs under anc/. The smaller Hexagon ZIP includes the exact input and catalog, with the proof files linked through the paper. The PDF has no byline. The [metadata](paper/metadata.txt) supplies the title, abstract and subject classifications.

## Other sources

- [paper/configuration.py](paper/configuration.py) draws Figure 1 with ReportLab. [Figure 2](verification/optional/Paper75/dev/figure.py) uses SciPy, PyMuPDF and pypdf. Run drawing and design programs in a scratch copy.
- [verification](verification) preserves the original verification distribution byte for byte, including the compact Lean listings, supporting notes and earlier construction sources. The historical TeX files keep the original links and section references in the notes usable. Use [paper/main.tex](paper/main.tex) for the unified manuscript.
- [development](development) preserves the supplied development scripts, including optional search, build and packaging programs. Some require historical inputs. They are outside the verification workflow and may overwrite generated data. Journal correspondence and review documents are omitted.

The arithmetic depends on exact file contents. Preserve line endings when copying the data. A file digest authenticates a comparison with a given reference copy only to the extent that the reference itself is trusted.
