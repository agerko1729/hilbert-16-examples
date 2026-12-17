# Upper bound on the divided central ovals

The optional Python program [generate.py](generate.py) reconstructs the data for the [Lean proof](../../../formal/lean/Quartic77/Upper/Chord/README.md). From this directory run

~~~sh
python -m pip install python-flint==0.9.0
python -B generate.py
~~~

Use Python 3.10 or later. The default run compares 307 Lean sources and reports any difference. Use **--output DIR** to also write copies to an empty directory. Use **--index 37**, for example, to recompute only interval 37. The indexing starts at zero. The default run also checks the broad chord primitive, the upper end of the wall and the assembly of all 46 intervals.

The [grid](grid.csv) lists the endpoints of the intervals in units of $2^{-22}$. Each row gives a precision for the coefficient numerators, a target error in bits, a choice of lower bound for $Q$, the two interpolation degrees and a subdivision. A slash starts a new contour coordinate. A digit $k$ represents a fraction $2^{-k}$ of the current coordinate interval.

[arcs.py](arcs.py) matches wall contacts and computes candidate polynomials for $U,W,Q,K$ and two primitives. The independent variables are the right contact abscissa and an arc parameter. The contour is divided into 1,089 panels. Rounding the common endpoints before fixing the two lowest coefficients makes adjacent panels agree exactly. [render.py](render.py) packs the coefficient rows and proposes bounds on the weighted derivative. It uses the recurrence in [chord.py](../../chord.py) through weighted degree 74 to cover the region near tangency.

The Python calculations propose integers for the checker. The Lean proof verifies the residuals, contour errors, signs and implications for periodic orbits independently of Python.
