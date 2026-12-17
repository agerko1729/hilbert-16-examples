import Quartic75.Low.LOMidMass

/-! # Replace a difference of potentials by integrals between the contacts -/
namespace LowChord
open MeasureTheory
noncomputable section
set_option autoImplicit false

def axisMass (g : Bool → ℝ → ℝ → ℝ) (i : Bool) (F : ℝ) :=
  ∫ s in X i (x false F)..X i (x true F), g i F s

theorem diff_mass {g : Bool → ℝ → ℝ → ℝ} {F : ℝ} (hc : ∀ i, Continuous (g i F)) :
    diff (mass g F) F = axisMass g true F - axisMass g false F := by
  have he (i : Bool) :
      (∫ s in 0..X i (x false F), g i F s) + axisMass g i F =
      (∫ s in 0..X i (x true F), g i F s) :=
    intervalIntegral.integral_add_adjacent_intervals ((hc i).intervalIntegrable _ _)
      ((hc i).intervalIntegrable _ _)
  unfold diff mass
  rw [← he true,← he false]
  ring

theorem diff_mass_D (F : ℝ) : diff (mass D F) F = axisMass D true F - axisMass D false F :=
  diff_mass (fun i => Ds_cont i F)

theorem diff_mass_A (F : ℝ) : diff (mass A F) F = axisMass A true F - axisMass A false F :=
  diff_mass (fun i => As_cont i F)

end
end LowChord
