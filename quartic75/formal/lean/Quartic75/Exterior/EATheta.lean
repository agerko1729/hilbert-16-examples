import Quartic75.Exterior.EAThetaBase
import Quartic75.Exterior.EAPolar

namespace Annular75
noncomputable section
open Set Real

theorem H_false {j : Bool} {h : ℝ} (hh : h ∈ Ioo (57/10:ℝ) (hi j)) (s : ℝ) :
    H j false s h = -(rad j false s (R j false s h) * d1 (R j false) s h + ang j false s (R j false s h)) := by
  have hr := R_lower (j:=j) (b := false) (s := s) hh
  have hn : d2 (A j false) s (R j false s h) ≠ 0 := by linarith
  have hd := (R_s (j:=j) (b := false) (s := s) hh).deriv
  change d1 (R j false) s h = _ at hd
  rw [hd]
  unfold H Num Denom
  rw [show rate false = 0 from rfl,zero_mul,add_zero]
  field_simp
  ring

end
end Annular75
