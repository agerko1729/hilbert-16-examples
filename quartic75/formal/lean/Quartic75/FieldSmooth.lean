import Quartic75.FieldModel
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of the physical vector field -/

namespace Quartic75
noncomputable section

theorem Form.contDiff (a : Form n) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun w : ℝ × ℝ => a.value w.1 1 w.2) := by
  induction a with
  | x => exact contDiff_fst
  | l => exact contDiff_const
  | z => exact contDiff_snd
  | scale c a h => exact contDiff_const.mul h
  | add a b h l => exact h.add l
  | mul a b h l => exact h.mul l

theorem field_contDiff (k : WithTop ℕ∞) : ContDiff ℝ k field := by
  have h : field = fun w : ℝ × ℝ => (Model.P.value w.1 1 w.2, Model.H.value w.1 1 w.2) :=
    funext fun w => field_eval w.1 w.2
  rw [h]
  exact (Model.P.contDiff k).prodMk (Model.H.contDiff k)

theorem field_lipschitz : LocallyLipschitz field := (field_contDiff 1).locallyLipschitz

end
end Quartic75
