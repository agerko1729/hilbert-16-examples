import Quartic75.Exterior.PKChange
import Quartic75.Exterior.PKWallEq

/-! # The exact nominal periods on the two peaks -/
namespace PKChord
noncomputable section
open Peak75.Nominal (test lower upper uD uD_cont prim_diff)
set_option autoImplicit false

theorem N_eq (full : Bool) {l : ℝ} (ht : Good l) :
    N full l = arc full l + (if full then 0 else wall l) := by
  unfold N test h
  simp only [sub_sub_cancel]
  rw [ht.turns.eq,ht.contacts.eq]
  cases full
  · simp only [Bool.false_eq_true,if_false,arc,lower,ht.whole_eq,ht.patch_eq,wall_eq ht]
    have ha := ht.turns.pos
    have hb := ht.turns.pos.trans ht.turns.order
    have hl := ht.contacts.left.1
    have hr := ht.contacts.right.1
    rw [prim_diff (uD_cont (F l)) ha hb,prim_diff (uD_cont (F l)) hr hb,
      prim_diff (uD_cont (F l)) ha hl,prim_diff (uD_cont (F l)) hl hr]
    unfold Peak75.Nominal.wallBase Peak75.Nominal.base
    simp only [Peak75.Nominal.Q,Q,Dyadic.Contact.Q,Quartic75.Chart.Q,
      Dyadic.ChordForm.wallU,Dyadic.ChordForm.wallW]
    ring
  · simp only [if_true,arc,upper,add_zero,ht.whole_eq]
    ring

#print axioms N_eq
end
end PKChord
