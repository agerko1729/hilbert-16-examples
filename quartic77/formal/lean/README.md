# Lean verification for the integer-exponent quartic

[ODE statement](Quartic77/Statement.lean) · [Proof of the count](Quartic77/Conclusion.lean) · [Field](Quartic77/Concrete.lean) · [Theorem types and axioms](../../checks/lean.txt) · [Kernel replay](../../checks/replay.md)

**Lean proves a lower bound of 77.** The integer-exponent quartic of Section 11 has at least 77 distinct hyperbolic limit cycles. The main theorem has no hypotheses.

```lean
theorem Quartic77.Concrete.at_least_77 :
    (77 : ℕ∞) ≤ (Quartic75.Dynamics.hyperbolicCycles Quartic77.Concrete.system).encard
```

- `Quartic77.Concrete.disjoint_cycles_77` gives 77 pairwise disjoint images in the polynomial plane.
- `Quartic77.Concrete.limit_cycles_77` gives the same lower bound for the set of all limit cycles, including any nonhyperbolic ones.
- `Quartic77.quartic_example_77` gives two rational polynomials of degree four and 77 nonconstant periodic solutions with disjoint, isolated images. [Statement.lean](Quartic77/Statement.lean) formulates this conclusion using Mathlib alone.

[Assembly.lean](Quartic77/Assembly.lean) separates the regions for the same field. The numerical hypotheses of earlier lemmas are discharged inside Lean.

| Proof | Region | Cycles |
| --- | --- | ---: |
| [FortyTwo](Quartic77/Macro/FortyTwo.lean) | Divided central | 2 × (10 + 4 + 7) |
| [Fifteen](Quartic77/Exterior/Fifteen.lean) | Between the conics | 2 × 3 + 8 + 1 |
| [FOTwenty](Quartic77/Full/FOTwenty.lean) | Whole central | 20 |

**We do not have an exact count for this field.** The injection of 77 labels into orbit images has no surjectivity claim. There is no upper bound on `(cycles system).encard` in this proof.

## Constraints on every orbit

The [separate audit](UpperAudit.lean) checks global orbit estimates for the same concrete field. The proof starts with an arbitrary nonconstant periodic orbit. A polynomial barrier excludes the chart boundary. The lifted orbit admits a simple regular parametrization, with variation at most 48 over one traversal and a continuous majorant of integral at most $96r$ for the part in a square of side $2r$. The crossing argument uses a locally constant smoothed index and a small transverse offset. The vanishing period and exact reference calibration exclude an entire band near the two conics. [`Upper.Height`](Quartic77/Upper/Height.lean) bounds the log energy between −29.75 and 0 with oscillation at most $10^{50000}\epsilon$. [`Full77.Touch.avoid`](Quartic77/Upper/TouchExclusion.lean) excludes $|E_0-f_\tau|\le 3\cdot 10^{-4000}$ pointwise on every orbit inside the ellipse. It uses a local test for closed curves, the sign of the angular derivative at contact, and a comparison with a regular oval of positive mean. These facts do not yet imply a global upper bound on the number of cycles.

Run `lake env python replay.py --upper --jobs 2` to recompile this proof independently and check its axioms. The [transcript](../../checks/upper.txt) records the hypotheses and conclusions.

## Reproduce

Use the pinned Lean and Mathlib 4.30.0 toolchain and keep the sibling `quartic75` directory. From this directory run

```sh
lake exe cache get
lake build +Quartic77
lake env python replay.py --audit-only --out transcript.txt
```

For a clean local rebuild with limited parallelism, after fetching the Mathlib cache run

```sh
lake env python replay.py --jobs 2 --out transcript.txt
```

This needs Python 3.10 or later. It rebuilds every local dependency, including the imports from `quartic75`, in a temporary directory and allows only `propext`, `Classical.choice` and `Quot.sound` in the theorem audit. Allow several hours. The large arithmetic checks use `decide +kernel`. Lean checks the supplied integer data directly. No Python or Arb result is assumed.

## Integer data

See the [divided central proof guide](Quartic77/Macro/README.md). The optional scripts for [chords](../../verification/chord.py), [intermediate central heights](../../verification/central/), [three peak cycles](../../verification/early/) and [six more peak cycles](../../verification/late/) regenerate the proposals and compare them with the tables in the source. Run `python -I -B verification/chord.py --check` from the quartic77 directory. The other three directories give their own commands.

### Whole central ovals

[FOVer0](Quartic77/Full/FOVer0.lean) through [FOVer5](Quartic77/Full/FOVer5.lean) certify three polynomial residuals at 24 sample heights on each angular panel. [FOReal](Quartic77/Full/FOReal.lean) gives uniform estimates of the period and its derivative. [FOObtain](Quartic77/Full/FOObtain.lean) transfers the bounds to the twenty model windows.

The following optional checks need python-flint 0.9.0. Run them from the [quartic77 directory](../../), two levels above this directory.

```sh
python -I -B verification/full_panels.py
python -I -B verification/generate_full.py --check
```

The first command checks the tables by ordinary integer polynomial multiplication and compares the resulting period polynomials. The second regenerates the proposed data and compares every coefficient with the Lean literals. Use `--out candidate.json.gz` in place of `--check` to save a copy to a new file.

## Scope

All names below start with `Quartic77.`.

| Theorem | What Lean checks |
| --- | --- |
| `Concrete.degrees`, `Concrete.system_projective` | Both rational coordinate polynomials have degree four and satisfy the auxiliary field formula off Z = 0. |
| `Concrete.K_factor`, `Concrete.tangency` | Exact factorization and stationary contact equation on the cut. |
| `Concrete.moment_integral` | The rational recurrence evaluates the corresponding real polynomial integral. |
| `Concrete.t0_eq_calibrated`, `Concrete.reference_eq_target` | The calibration lies within the input tolerance. The rational reference difference is exactly −10⁻³⁰⁰⁰⁰. |
| `Tangency.forty_models` | The comparison polynomials have 40 simple zeros distinguished by side and energy throughout the stated coefficient range. |
| `Tangency.forty_transfer`, `Count.with_models` | Transfer and counting results with explicit hypotheses for the actual maps. |
| `Concrete.count_of_returns` | Given seven suitable sections, their crossings and separation, at least 77 distinct orbit images of the specified quartic have hyperbolic returns. |

The output uses [the dynamical definitions in the 75 project](../../../quartic75/formal/lean/Quartic75/DynamicsReturn.lean). The 39/38 stability split and the multiplicity family are outside the Lean result.
