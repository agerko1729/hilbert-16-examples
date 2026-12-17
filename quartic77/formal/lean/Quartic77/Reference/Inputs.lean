import Quartic77.Reference.States
import Quartic77.ConcreteBounds

/-! # Accuracy of the three input values used for the ellipse moments -/
namespace Quartic77.Concrete.Reference
open Grid
set_option maxRecDepth 65536
set_option exponentiation.threshold 512

theorem S_pos : 0 < S := pow_pos (by decide) _

theorem k_approx : Approx (ell/A) (val S k) (1/S) := by
  constructor
  · unfold val
    positivity
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem vm_approx : Approx (r Input.xm) (val S vm) (1/S) := by
  constructor
  · unfold val
    positivity
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem vp_approx : Approx (r xp) (val S vp) (1/S) := by
  constructor
  · unfold val
    positivity
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem S_approx : Approx 1 (val S S) (1/S) := by
  rw [val, div_self (Nat.cast_ne_zero.mpr S_pos.ne')]
  exact ⟨zero_le_one, le_rfl, le_rfl, le_add_of_nonneg_right (by positivity)⟩

end Quartic77.Concrete.Reference
