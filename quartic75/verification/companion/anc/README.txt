Exactly 75 limit cycles in a fixed rational planar quartic
===========================================================

This supplement concerns the same coefficients as the paper "A planar
quartic with rational coefficients and at least 75 hyperbolic limit
cycles". The ancillary directory contains the complete computational
checks needed for the exact count, the proof notes cited by the
supplement, and the original paper sources and numerical inputs. The
archive does not contain the separate Lean project for the lower bound.
There is no Lean proof of the upper bound. The author byline is open.

From the directory containing main.tex, use pdflatex main.tex twice
or tectonic main.tex. The figure source regions.pdf is included.
From the anc directory run

    python -I -B check_all.py

Use a Python installation with python-flint available in isolated mode.
Tested on Python 3.14.3 and python-flint 0.9.0. All checks must return
success. A complete run ends with "14 full commands passed". To run
up to three processes simultaneously, add --parallel. A partial test
with --smoke does not validate the result. The script checks the
numerical input manifest and counts of interpolation nodes. Different
versions of the libraries may produce different adaptive covers.

The supplement, the notes it cites, and the original article provide
the analytic arguments. No finite set of tests at isolated energies
proves a global upper bound on its own. See Section 8 for the map
of these arguments and scripts. The files in the Paper75/arxiv
directory reproduce the typeset article sources and the numerical
checks only. Instructions there referring to optional Lean files
apply to the original distribution. Auxiliary scripts for earlier
experiments build no part of the certificate and are omitted here.

SHA-256 of the input coefficients.json after CRLF normalization

    03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c

The count holds throughout some open coefficient neighborhood of the
specified field. The argument gives no size for this neighborhood and
no upper bound on the number of limit cycles in arbitrary quartics.
The work has received internal AI-assisted review only.
