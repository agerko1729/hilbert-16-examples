# Verification of the lower bound

The [theorem](../formal/lean/Quartic77/Conclusion.lean) and [axiom transcript](lean.txt) are from [commit 40cc95b](https://github.com/agerko1729/hilbert-16-examples/commit/40cc95bb8772b941b6331de7b80dea7bc9bdc325). This record covers the earlier lower bound for the integer-exponent quartic. See the [verification of the exact count](exact.md) for the subsequent proof that these 77 images exhaust all nonconstant periodic solutions.

## What was checked

The project uses Lean 4.30.0 and Mathlib commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The local build was incremental. The audit uses 528 files from this project and 57 from `quartic75`. In [Audit.lean](../formal/lean/Audit.lean) two type checks require the specified lower bound and the [ODE existence statement](../formal/lean/Quartic77/Statement.lean) without additional hypotheses. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

We sent the declarations in the proof of the lower bound to Lean's kernel a second time. To limit the time and memory required, we used `Lean.Environment.replay` in stages. This checks stored proof objects with the same Lean kernel. It is separate from a fresh rebuild of the source files.

| Module or group under `Quartic77` | Replay |
| --- | --- |
| `Conclusion` at [commit 3167365](https://github.com/agerko1729/hilbert-16-examples/commit/3167365180cab20a7943abd336d5324d4de400a5) | From an empty environment, including all imports. This covers `ThirtyFour`, `Witness`, `Full.FOTwenty` and their dependencies. |
| `Macro.FortyTwo` | 2,958 additional declarations relative to `ThirtyFour` and `Full.FOPackTrim`. |
| `Exterior.PKTotal`, `Early.Coordinates` | 1,441 and 754 additional declarations, starting with `ThirtyFour`. |
| `Exterior.PKRow*`, `Early.Batch*` | 12 and 65 modules checked separately against their imports. The two groups import `Exterior.PKTotal` and `Early.Coordinates`, respectively. |
| `Exterior.Fifteen` | 1,460 additional declarations relative to `ThirtyFour` and the two groups of arithmetic modules. |
| `Conclusion` at 40cc95b | Replayed against its four verified imports. |

The declaration counts are the sizes of the input maps. Lean skips unsafe and partial definitions and checks the generated constructors and recursors. The numerical modules are counted by file. All the imports of the earlier `Conclusion` are unchanged in 40cc95b. The two commits let us divide the replay into stages. The current source builds without checking out a historical revision.

## Reproduce

For a fresh rebuild of the entire local graph from source, follow the [Lean instructions](../formal/lean/README.md). A single replay of the compiled theorem and all its imports can also be requested with `lake env leanchecker --fresh Quartic77.Conclusion`. This can take many hours. On Windows a default-stack fresh replay of an earlier result failed. The successful staged replays ran on dedicated Lean threads with `-s262144` (a 256 MiB stack).

Both interval verifiers passed using a Git archive of 40cc95b. The independent checks also covered the two 77-row catalogs, the proposed polynomial data and the decimal tables in the PDF. The Python programs supply no premises for the Lean result.
