# Lean verification for the integer-exponent quartic

[Theorem statements and axioms](../../checks/lean.txt) · [Field definition](Quartic77/Concrete.lean) · [Count](Quartic77/Results.lean)

**Unconditional lower bound of 20.** [Center77.twenty](Quartic77/Flow/Twenty.lean) proves that the second field has at least 20 distinct hyperbolic limit cycles. It uses the ten pairs at tangency. [SignedTen](Quartic77/Model/SignedTen.lean) certifies the signs and derivatives of the limiting integrals. [Central](Quartic77/Flow/Central.lean) transfers these estimates to periodic solutions of the actual vector field and separates their images.

**The theorem for 77 remains conditional.** The parameter `h : Count.ReturnData Concrete.system` in `Concrete.count_of_returns` has no supplied witness. Neither theorem rules out additional cycles.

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

The output uses [the dynamical definitions in the 75 project](../../../quartic75/formal/lean/Quartic75/DynamicsReturn.lean). The groups missing from the unconditional theorem are the other 11 central pairs, the 15 exterior cycles and the 20 whole central cycles. The 39/38 stability split and the multiplicity family are also outside the Lean result.
