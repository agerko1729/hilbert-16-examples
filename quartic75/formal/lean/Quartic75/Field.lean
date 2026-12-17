import Quartic75.FieldDegree
import Quartic75.FieldSmooth
import Quartic75.FieldEnergy
import Quartic75.FieldRows

/-!
# The explicit rational quartic

The data in `Quartic75.Data` define two rational polynomials `polyX` and
`polyZ`. The autonomous vector field `field` evaluates them on the real plane.

* `degrees` gives the exact total degree of both components.
* `Model.coefficient_bounds` and `coefficient_perturbation` bound their coefficients.
* `field_lipschitz` gives local Lipschitz continuity everywhere.
* `field_projective` identifies the field with the auxiliary formula away from Z = 0.
* `Aux.trajectory` and `Aux.velocity_kernel` give the auxiliary equations along solutions.
* `Aux.trajectory_energy` verifies the logarithmic energy identity along solutions.
* `Rows.axis_numerators` and `Rows.correction_eq` check the algebra of the six corrections.

The external script `tools/field_data.py` checks that the finite decimal input
literals in `FieldData.lean` agree with the archived coefficient file.
-/
