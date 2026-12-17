import Quartic77.Flow.CCTheta
import Quartic77.Upper.Chord.BPolar

/-! # Extension of Flow.CCTheta down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
noncomputable section
open Set Real

def H (j b : Bool) (s h : ℝ) := Num j b s (R j b s h) / Denom j b s (R j b s h)

theorem H_false {j : Bool} {h : ℝ} (hh : h ∈ Ioo (1/10^4037:ℝ) 33) (s : ℝ) :
    H j false s h = -(p j false s (R j false s h) * d1 (R j false) s h + w j false s (R j false s h)) := by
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
end Center77.Wider
