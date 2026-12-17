# Lean verification for the integer-exponent quartic

[Theorem statements and axioms](../../checks/lean.txt) · [Field definition](Quartic77/Concrete.lean) · [Count](Quartic77/ThirtyFour.lean)

**Unconditional lower bound of 34.** [Concrete.at_least_34](Quartic77/ThirtyFour.lean) counts distinct hyperbolic limit cycles for the integer-exponent quartic. [SignedTen](Quartic77/Model/SignedTen.lean) and [FirstFour](Quartic77/Macro/FirstFour.lean) cover 14 pairs on divided central ovals. [AnnularSix](Quartic77/Exterior/AnnularSix.lean) supplies the three annular pairs.

**The theorem for 77 remains conditional.** [Concrete.lower_of_remaining](Quartic77/ThirtyFour.lean) reduces the count to signed intervals for seven more pairs and nine peak cycles, and a bound on the full-oval period and its first derivative. The latter would give twenty more cycles. [Assembly](Quartic77/Assembly.lean) proves the regions are disjoint. The first-return arguments use the specified field. There is no global exclusion theorem.

## Reproduce

Use the pinned Lean and Mathlib 4.30.0 toolchain and keep the sibling `quartic75` directory. From this directory run

```sh
lake exe cache get
lake build +Quartic77
lake env lean -DwarningAsError=true Audit.lean
```

Alternatively, after fetching the Mathlib cache, run `lake env python replay.py --jobs 2` with Python 3.10 or later. It recompiles the entire local dependency graph in a temporary directory and allows only `propext`, `Classical.choice` and `Quot.sound` in the audit. Pass `--out transcript.txt` to save the full report. The Python and Arb calculations are not used as axioms.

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
