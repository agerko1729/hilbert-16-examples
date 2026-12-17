This is the original project guide. The extension in this archive
proves a lower bound of 75 hyperbolic cycles unconditionally. See
FULL.txt for its scope, proof guide and build instructions.

Lean project for a rational quartic with 75 hyperbolic limit cycles

Scope
-----
The project proves that the two components of the fixed rational field
have degree four. It also proves, without numerical or analytic
hypotheses, the following result about the limiting integral.

    Quartic75.Actual.seven

Each of the seven narrowed intervals nearest v = 0 contains one zero of
Dyadic.ChordForm.chord. The zeros are distinct and interior, the
derivative at each is nonzero, and there are no other zeros in
these seven closed intervals. See Tangency/DYCertified inside
Quartic75/. The endpoints are Cheb.ordinary times ChordSigns.lower and
ChordSigns.upper. The definition uses the real wall and the oriented
level arc. DYForm also identifies it with the integral in the
article. The negative side is an odd extension in the parameter v.
These seven zeros are of a limiting contour integral. Connecting
them to two sets of cycles requires separate bounds on the flow.

Three conditional theorems concern 75 cycles. There is still no
unconditional kernel proof of the cycle count.

The ODE definition counts images of nonconstant periodic solutions. Each
image has an open neighborhood meeting no other periodic orbit. It has
a transverse first return with positive derivative different from one.
Only forward-time first returns occur in the definition. The proof
inverts a return germ if the calculation used negative time.

The main implications have the following form.

    h : Quartic75.ReturnData
    Quartic75.hyperbolic_count_of_return_data h

    h : Quartic75.AnalyticData
    Quartic75.hyperbolic_count_of_analytic_data h

    h : Quartic75.ContactData
    Quartic75.hyperbolic_count_of_contact_data h

Each conclusion states that (Dynamics.hyperbolicCycles field).encard
is at least 75. The definitions are in Quartic75/Main.lean,
Quartic75/Analytic.lean and Quartic75/Tangency/DYMain.lean. None
of the input structures requires fixed points or periodic orbits.

ReturnData asks for estimates on the returns and limiting functions.
AnalyticData derives the comparisons from bounds on paths and
holomorphic functions. ContactData goes further. It fixes the odd
Taylor coefficients of the oriented short-chord integral, proves
the two normalized tail bounds and uses the same coefficients for
the uncut ovals. It assumes twelve numerical bounds on the even
coefficients of the uncut expansion. Run check.py --inner in anc to recompute
these enclosures with full_slope.py. The arithmetic of the binomial shift
and the estimates on the odd coefficients use only the kernel.

All three need actual trajectories on open intervals of section
marks, their geometry and independent analytic or numerical facts.
ContactData requires the identification of the upper test with
the contour on a short positive interval, the values and slopes
of the remaining contour tests, the series for M with bounds on
the even coefficients and the comparison with finite returns.
The path estimates must refer to the same returns as the physical
trajectory segments. The project does not construct this information.
The identification of the paths as projections of those segments
and the remaining quadrature results are external to Lean.
No Python computation is admitted as an axiom.

What to read
------------
The module names below refer to files under Quartic75/.

  Field, FieldData, FieldDegree      Exact rational coefficients and degrees
  FieldFlow, FieldEnergy, FieldRows  Coordinate and differential identities
  ChartBounds                       Inequalities for the fixed geometry
  LowSlope, Late, Exterior, Chord    The 59 exterior brackets
  LowWall, Variation, ExteriorVariation
                                    Boundary and variation identities
  ChebFull, Mixed                   The 16 windows and analytic bounds
  Dynamics, DynamicsGeometry        Periodicity, isolation and separation
  Combined, Main, Analytic          Assembly and remaining assumptions

The proof for the seven short intervals is in Quartic75/Tangency/.
The following is one way to read it.

  DYForm, DYChange          The two wall contacts, the arc and the integral
  DYWallChart, DYRealWall   The signed local coordinate and its inverse
  DYLagrange, DYBeta        Substitution and integration of power series terms
  DYActual                  The finite expansion with an error of order 26
  DYComplexCap              A bounded holomorphic continuation of the integral
  DYComplexSeries           Taylor bounds from a circle of radius 0.00014
  DYFormula                 The finite arithmetic recurrence
  DYCheck, DYJets, DYOps    Equality with explicit expressions and
                            outward-rounded enclosures in the kernel
  DYSeven, DYCertified      Existence, derivative and uniqueness in each window
  DYFullSeries, DYShift     The uncut series estimate and polynomial comparison
  DYMain                    Conditional count using the proved chord expansion

The proof uses a smaller complex disk than the numerical argument
in the paper. For odd degrees k ≥ 27 it obtains |c_k| ≤ 16000^k.
At the specified scale this bound suffices in both series.
The large file DYJets checks integer interval operations at 1200
bits. DYCheck checks all twelve expressions against the independent
recurrence. These modules can take several minutes to compile.

The extension and uniqueness arguments and the definitions of closed
orbits and isolation draw on the FourCycles development in the repository
https://github.com/agerko1729/hilbert-16-quadratic . See the manuscript
for the software attribution and references to Lean and mathlib.

Building
--------
The project uses Lean 4.30.0 and mathlib v4.30.0, at the revisions
pinned in lake-manifest.json. In this directory, with elan and the
pinned toolchain available, run

    lake exe cache get
    lake build Quartic75
    lake env lean Audit.lean

The first command obtains prebuilt dependencies and requires access
to the mathlib cache unless the dependencies are already available.
Audit.lean prints the input structures and the axioms of the key
theorems. Only propext, Classical.choice and Quot.sound should appear.
The input structures are hypotheses of the theorems. An axiom check
does not establish the hypotheses.

This optional check uses only the standard Python library.

    python -I -B tools/field_data.py ../coefficients.json

It compares all digits of the 24 inputs in FieldData.lean to the JSON
in the parent directory. The Python verifier in the manuscript archive
separately compares the expanded field to monomials.txt. Neither
external comparison runs in the Lean kernel.
