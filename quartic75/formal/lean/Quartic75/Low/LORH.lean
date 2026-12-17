import Quartic75.Low.LOInputs
import Quartic75.Low.LORHErr
import Quartic75.Low.RCTotal

/-! # Certified bounds on the ellipse term of the four low tests -/
namespace LowChord.RH
noncomputable section
set_option autoImplicit false

theorem accurate : Accurate := EllipseRef.reference_bounds

theorem bounds : RefBounds where
  small := by
    intro F h
    obtain ⟨hl,hu⟩ := small_of accurate h
    exact abs_le.mpr ⟨hl,hu.trans (by norm_num)⟩
  lower := fun h => lower_of accurate h
  upper := fun h => upper_of accurate h
  slope := fun h => slope_of accurate h

#print axioms EllipseRef.reference_bounds
#print axioms bounds
end
end LowChord.RH
