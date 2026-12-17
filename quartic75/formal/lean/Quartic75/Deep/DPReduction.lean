import Quartic75.Deep.DPReductionArc
import Quartic75.Deep.DPWallEq

/-! # Identification of the rescaled wall and level test -/

namespace DeepChord
open Quartic75 Dyadic
open Dyadic.ChordForm (wallU wallW wallPsi)
open WideChord (base)
noncomputable section
set_option autoImplicit false

/-- The common base primitive cancels at both contacts. -/
theorem N_eq {l : ℝ} (ht : Good l) : N l = wall l + arc l := by
  have hw : wall l = tau l * ((∫ t in x false l..x true l, wallPsi t) +
      base (wallU (x false l)) (wallW (x false l)) -
      base (wallU (x true l)) (wallW (x true l))) := wall_eq ht
  rw [N,ht.contacts.test_eq,Center75.Nominal.boundary,hw,Reduction.integral ht,
    Reduction.prim,Reduction.prim,(arc_end ht true).1,(arc_end ht true).2,
    (arc_end ht false).1,(arc_end ht false).2,Reduction.reduced,Reduction.reduced]
  ring

#print axioms N_eq
end
end DeepChord


