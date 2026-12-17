# Lean verification for the integer-exponent quartic

[ODE statement](Quartic77/Statement.lean) · [Proof of the count](Quartic77/Conclusion.lean) · [Field](Quartic77/Concrete.lean) · [Theorem types and axioms](../../checks/lean.txt)

**Unconditional lower bound of 54.** `Concrete.at_least_54` counts distinct hyperbolic cycles of one rational quartic. `Concrete.disjoint_cycles_54` gives 54 pairwise disjoint images. `quartic_example_54` states the result in terms of the ordinary differential equation, with an isolating open neighborhood for each image.

| Proof | Region | Cycles |
| --- | --- | ---: |
| [SignedTen](Quartic77/Model/SignedTen.lean) and [FirstFour](Quartic77/Macro/FirstFour.lean) | Divided central | 28 |
| [AnnularSix](Quartic77/Exterior/AnnularSix.lean) | Between the conics | 6 |
| [FOTwenty](Quartic77/Full/FOTwenty.lean) | Whole central | 20 |

**The theorem for 77 remains conditional.** [Concrete.lower_of_remaining](Quartic77/ThirtyFour.lean) uses signed intervals for seven more pairs, nine peak cycles and an estimate on the whole-oval period. [Full77.period_checked](Quartic77/Full/FOTwenty.lean) now supplies the latter. [Assembly](Quartic77/Assembly.lean) proves the regions are disjoint. There is no global exclusion theorem.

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

## Whole central ovals

[FOVer0](Quartic77/Full/FOVer0.lean) through [FOVer5](Quartic77/Full/FOVer5.lean) certify three polynomial residuals at 24 sample heights on each angular panel. [FOReal](Quartic77/Full/FOReal.lean) gives uniform estimates of the period and its derivative. [FOObtain](Quartic77/Full/FOObtain.lean) transfers the bounds to the twenty model windows.

The following optional checks need python-flint 0.9.0. Run them from the [quartic77 directory](../../), two levels above this directory.

```sh
python -I -B verification/full_panels.py
python -I -B verification/generate_full.py --out candidate.json.gz
python -I -B verification/full_panels.py candidate.json.gz
```

The first command checks the tables by ordinary integer polynomial multiplication and compares the resulting period polynomials. The others regenerate the proposed data and compare every coefficient with the Lean literals.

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
