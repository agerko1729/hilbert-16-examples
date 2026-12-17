Before building from the arXiv source
======================================

Start in anc and run

  python -I -B read_lean.py
  python -I -B make_full.py

The first command separates the Lean modules in the numbered UTF-8
listings in lean/. The header of each module gives its filename, its
SHA-256 digest after decoding and its length in bytes before decoding.
Only long decimal integers may be encoded as hex with the prefix 0X.
The script converts them back to decimal and checks every digest.
Literals with the ordinary prefix 0x are unchanged.

The second command regenerates seven large files of proposed coefficients.
It needs python-flint. See FullTables.txt in anc for versions and checks.
Neither command replaces a different file already in place. To verify an
existing set of files add --check to each command. Then proceed with
the instructions below or those in lean/FULL.txt.

An optional comparison in anc is

  python -I -B compare_field.py

It parses the field formulas in the restored Lean files and checks
all 90 rational entries in monomials.txt. This check uses Python
and python-flint. It is separate from the Lean proof.

A planar quartic with rational coefficients and at least 75 hyperbolic limit cycles

Reading the field
-----------------
The exact input is coefficients.json. All decimal strings are rational.
The first geometry entry is p. The formula in the paper gives the rotation
from the fourth entry t. Do not read the strings into floating-point numbers.
For the expanded field, monomials.txt uses epsilon = 10^(-50000000).
Each of the 30 rows denotes

    (a0 + a1*epsilon + a2*epsilon^2) * X^i * Z^j

in the named component. The same inputs and epsilon are used for all
75 brackets.

Checking the inequalities
-------------------------
The only nonstandard Python dependency is python-flint. The verifier
was tested with Python 3.14.3, python-flint 0.9.0 and FLINT 3.6.0.
Extract the source bundle into an empty directory. Keep the files
unchanged while the checks run. From anc, with that package installed,
run

    python -I -B check.py

For example, a clean virtual environment can install the tested release
with "python -m pip install python-flint==0.9.0". No network access is
needed for the verification itself. Leave assertions enabled. The
verifier checks the input digests and expands the field. It encloses
the integrals and checks the strict bounds used by the manuscript.
The final line on success is

    All arithmetic checks passed for the fixed field (75 hyperbolic brackets).

The optional selectors --plane, --outer and --inner run individual
parts. Only a run with all three parts verifies the full list of
arithmetic inequalities. Displayed values are rounded for readability.
The comparisons use enclosing balls before rounding. The reference
integral requires 19000 decimal digits of working precision. The
analytic part of the full-oval calculation uses 10240 complex nodes,
so the run can take several minutes. No root search or trajectory
simulation at epsilon is needed to reproduce the bounds.

An independent, optional calculation uses only the standard library.

    python -I -B short_chord.py

It recomputes the twelve short-chord coefficients at tangency by integer
interval arithmetic. The numbers and the associated seven simple zeros
of the limiting integral are also verified independently in Lean.

What these checks prove
-----------------------
The validity of the contour formulas, domain estimates, quadrature
allowances and the transfer of values and slopes to the true first
returns rests on the arguments in the manuscript. The Python
calculation trusts python-flint and its implementation of certified
arithmetic. Lean proves the lower bound of 75 for
this field with no outstanding hypotheses. See lean/FULL.txt for the
proof. The original guide in lean/README.txt predates this result.

The SHA-256 of coefficients.json is
03fc939d94dda083a793f327e14f0083d85da8abf5c72116df6ea37075f3d19c
The SHA-256 of monomials.txt is
f0f9bb058d390320b90e3d839a3e362e6cea854f733badf741e0c7a051e6c48d

The input file uses CRLF line endings and the table uses LF. The main
verifier restores these conventions before comparing the digests.
