# Lean proof of exactly 77 limit cycles

[Exact theorem](Quartic77/Exact.lean) · [ODE statement](Quartic77/ExactStatement.lean) · [The field](Quartic77/Concrete.lean) · [Audit](UpperAudit.lean) · [Theorem types and axioms](../../checks/upper.txt)

Import `Quartic77.Exact` for the **unconditional** count for the single field with exponent 2789.

```lean
import Quartic77.Exact

open Quartic77 Quartic75.Dynamics

example : (cycles Concrete.system).encard = 77 := Concrete.exactly_77
example : {Γ : Set Plane | PeriodicOrbit Concrete.system Γ}.encard = 77 :=
  Concrete.periodic_exactly_77
example : ExactlyCycles (polyX Concrete.raw) (polyZ Concrete.raw) 77 :=
  Concrete.exactly_77_solutions
```

The last statement uses only the [ODE definitions](Quartic77/Statement.lean) and Mathlib. It specifies two degree-four polynomials, 77 nonconstant periodic solutions with disjoint isolated images, and a unique label for the image of **every** nonconstant periodic solution. Additionally, `Concrete.periodic_eq_hyperbolic` identifies the full set of these images with the set of hyperbolic limit cycles.

## Reproduce

Use the pinned Lean and Mathlib 4.30.0 toolchain and keep the sibling `quartic75` directory. From this directory run

```sh
lake exe cache get
lake env python replay.py --upper --jobs 2 --out transcript.txt
```

This needs Python 3.10 or later. It rebuilds every local dependency, including the imports from `quartic75`, in a temporary directory. Allow many hours and several GB of free disk space and memory. Reduce `--jobs` to 1 if memory is limited. The integer calculations use `decide +kernel`. The audit checks the final types and permits only `propext`, `Classical.choice` and `Quot.sound`. No result from a numerical library or coefficient generator is assumed.

For a persistent build using Lake, run

```sh
lake build +Quartic77.Exact
lake env python replay.py --upper --audit-only --out transcript.txt
```

The second command checks the theorem types and axioms using already compiled dependencies. To list the complete source graph use `python replay.py --upper --list`. Omitting `--upper` selects the [earlier lower-bound audit](Audit.lean). See the [verification record](../../checks/exact.md) for the checks performed here.

## Proof structure

The [lower bound](Quartic77/Conclusion.lean) provides 77 pairwise disjoint hyperbolic images. The [upper bound](Quartic77/Upper/Cover.lean) begins with an arbitrary nonconstant periodic solution. In the auxiliary plane its variation is at most 48 per traversal and at most $96r$ in any square of side $2r$. The comparison with the calibrated reference integral excludes both conics. The raw height with the logarithmic wall term has oscillation at most $10^{50000}\epsilon$. A separate argument excludes the entire central transition at contact. The three remaining cases have the following bounds.

| Region | Lower bound | Upper bound | Argument |
| --- | ---: | ---: | --- |
| Divided central | [42](Quartic77/Macro/FortyTwo.lean) | [42](Quartic77/Upper/Chord/Conclusion.lean) | [21 fixed points on each side](Quartic77/Upper/Chord/README.md) |
| Whole central | [20](Quartic77/Full/FOTwenty.lean) | [20](Quartic77/Upper/Full/Complete.lean) | [Comparison on the short and remaining ovals](Quartic77/Upper/Full/Guide.md) |
| Exterior | [15](Quartic77/Exterior/Fifteen.lean) | [15](Quartic77/Upper/Exterior/LowerLaunch.lean) | [Arbitrary-orbit reduction](Quartic77/Upper/Detect/Capture.lean) and [counts on four return sections](../../verification/exterior/PROOF.md) |

The three bounds are combined by the cardinality inequality for unions. [Exhaustion.lean](Quartic77/Upper/Exhaustion.lean) uses the known injection of 77 labels into the periodic images. Equality of finite cardinalities gives surjectivity. [Exact.lean](Quartic77/Exact.lean) supplies the verified arithmetic hypotheses of the coverage theorem and concludes the exact count. `Concrete.region_counts` gives the exact sizes of the three disjoint families from the lower bound. `Concrete.exterior_exactly_15` also counts all periodic images meeting the exterior, independently of the central upper bounds.

## Integer data

For the upper bound see the optional proposals for the [central chords](../../verification/central/upper/README.md), [whole ovals](../../verification/generate_full_upper.py) and [exterior periods](../../verification/exterior/README.md). The Lean checks use integer polynomial residuals to bound the errors uniformly between probes.

### Lower bound

See the [divided central proof guide](Quartic77/Macro/README.md). The optional scripts for [chords](../../verification/chord.py), [intermediate central heights](../../verification/central/), [three peak cycles](../../verification/early/) and [six more peak cycles](../../verification/late/) regenerate the proposals and compare them with the tables in the source. Run `python -I -B verification/chord.py --check` from the quartic77 directory. The other three directories give their own commands.

### Whole central ovals

[FOVer0](Quartic77/Full/FOVer0.lean) through [FOVer5](Quartic77/Full/FOVer5.lean) certify three polynomial residuals at 24 sample heights on each angular panel. [FOReal](Quartic77/Full/FOReal.lean) gives uniform estimates of the period and its derivative. [FOObtain](Quartic77/Full/FOObtain.lean) transfers the bounds to the twenty model windows.

The following optional checks need python-flint 0.9.0. Run them from the [quartic77 directory](../../), two levels above this directory.

```sh
python -I -B verification/full_panels.py
python -I -B verification/generate_full.py --check
```

The first command checks the tables by ordinary integer polynomial multiplication and compares the resulting period polynomials. The second regenerates the proposed data and compares every coefficient with the Lean literals. Use `--out candidate.json.gz` in place of `--check` to save a copy to a new file.

## Other checked results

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
