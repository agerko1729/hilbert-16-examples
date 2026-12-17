# Exact count for the quartic with exponent 2789

The [theorems](../formal/lean/Quartic77/Exact.lean) and [audit](../formal/lean/UpperAudit.lean) refer to `Quartic77.Concrete.system`. Both polynomials have degree four. In particular, the [ODE statement](../formal/lean/Quartic77/ExactStatement.lean) includes isolation and exhausts every solution with a nonconstant image and a positive period.

## What was checked

- Lean 4.30.0 and Mathlib commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`.
- An incremental source build of the dependencies of `Quartic77.Exact`. The final audit reached 1,338 local modules, including the audit itself, and 57 modules of the unchanged `quartic75` project. Lean checked the polynomial tables with exact integer arithmetic, using `decide +kernel`.
- Four independent type ascriptions in the audit require the final conclusions without any hypothesis. They check the count of all limit cycles, the count of all periodic images, the equality with the hyperbolic cycles and the explicit ODE formulation.
- The [transcript](upper.txt) was produced by `replay.py --upper --audit-only` against the compiled objects. Only `propext`, `Classical.choice` and `Quot.sound` occur. The [earlier lower bound and its kernel replay](replay.md) are recorded separately.

## Additional kernel checks

We used `Lean.Environment.replay` on stored proof objects. For each group we took the declarations in the target imports whose names were absent from the indicated baseline. The number given is the size of that map. Lean checks safe declarations, including the generated constructors and recursors. This is a second pass with the same kernel.

| Target under `Quartic77` | Baseline | Declarations |
| --- | --- | ---: |
| `Upper.Cover` | The previously checked lower bound in `Conclusion` | 8,961 |
| `Upper.Chord.{ArcFast, Layout, TailCover}` and `Upper.Full.{BroadMoment, GridStage, ScaledRow, GridFast}` | `Upper.Cover` | 3,620 |
| `Upper.Full.Band1` through `Band6` | Both groups above | 75 |
| `Upper.Exterior.Tables.S30` through `S33` | `Upper.Cover` | 204 |
| `Exact` | The first two groups plus the arithmetic modules described below | 40 |

The last baseline imports the 46 `Upper.Chord.Cells.A*S` modules with their packet and join dependencies, the 37 `Upper.Exterior.Tables.S*` modules and the 51 `Upper.Full.Band*Arc*` modules. Together these imports cover 382 arithmetic modules beyond the first three groups. The remaining 21 modules assemble the conclusions. All 382 passed kernel checks at compilation. The second pass over the arithmetic tables was limited to the four exterior samples listed above. This record does not claim a fresh replay of every stored declaration.

With all objects built, the standard command for a single kernel replay from an empty environment is `lake env leanchecker --fresh Quartic77.Exact`. The separate stages here used dedicated Lean threads with a 256 MiB stack under Windows.

## Rebuild from source

From [the Lean directory](../formal/lean/) run

~~~sh
lake exe cache get
lake env python replay.py --upper --jobs 2 --out transcript.txt
~~~

This invocation compiles the entire local proof graph in a temporary directory. It needs the pinned external dependency cache. It may take many hours. The log above is from incremental compilation and the subsequent checks. We did not perform this one-shot clean rebuild.

## Independent data comparisons

- The [chord generator](../verification/central/upper/) reproduced 307 Lean sources covering 1,089 contour panels. The earlier short-chord generator with its default degree reproduced its earlier output.
- The [exterior generator](../verification/exterior/) reproduced all 37 tables and the common sign tests. An independent check also matched the 19 fixed coefficients used by the tables.
- The [whole-oval generator](../verification/generate_full_upper.py) matched all 1,521,938 listed coefficient entries, the auxiliary scalar polynomials and the matching values at panel edges. Each of the six bands was regenerated from scratch using `--check --band`.
- The [input comparison](../verification/export_input.py) and [typeset table comparison](../verification/appendix.py) checked the 24 rationals against the Lean definition and all 36 entries in the two appendices against the PDF.

These checks help reproduce the integer proposals. The final theorems are unconditional.

The stability split and the count for the other quartic are outside this Lean result. The upper bound of 77 applies only to the specified polynomial pair. For the class of all planar quartics the consequence is $H(4)\ge77$.
