import Quartic75.Exterior.PEData
import Quartic75.Low.LORH
import Quartic75.Low.LOAxisBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Decay of the calibrated ellipse term at the peak heights -/
namespace PeakEarly
open Quartic75
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

theorem ref_der (F : ℝ) : HasDerivAt LowChord.ref (-Chart.m*LowChord.ref F) F := by
  have hp := (LowChord.weight_pos F).ne'
  apply ((hasDerivAt_const F (EllipseRef.A^(Chart.m-1:ℝ)*EllipseRef.reference)).div
    (LowChord.weight_der F) hp).congr_deriv
  unfold LowChord.ref
  field_simp
  ring

theorem Window.ref_error (ht : Window F) : |LowChord.ref F| ≤ 1/10^60 := by
  have hr : 2/1000 ≤ Real.exp (F-1) := by
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
    linarith only [ht.1,Real.exp_one_lt_three]
  have hh := LowChord.RH.bounds.small hr
  have hm : (10:ℝ)^60 ≤ Real.exp Chart.m := calc
    _ ≤ (2:ℝ)^200 := by norm_num
    _ ≤ (Real.exp 1)^200 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ ≤ Real.exp Chart.m := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [Chart.m_bounds.1]
  have he : LowChord.ref (F-1) = LowChord.ref F * Real.exp Chart.m := by
    unfold LowChord.ref weight
    rw [mul_sub,mul_one,Real.exp_sub]
    field_simp
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)] at hh
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans hh)

theorem Window.ref_slope (ht : Window F) : |deriv LowChord.ref F| ≤ 1/10^8 := by
  rw [(ref_der F).deriv,abs_mul,abs_neg,abs_of_pos Chart.m_pos]
  exact (mul_le_mul Chart.m_bounds.2.le ht.ref_error (abs_nonneg _) (by norm_num)).trans (by norm_num)

#print axioms Window.ref_error
end
end PeakEarly

