import Quartic75.Exterior.PEPanelEllipseBase

/-! # Truncating the portion below three quarters of the endpoint -/
namespace PeakEarly.Verify.Ell
noncomputable section
open Quartic75 Set MeasureTheory
set_option autoImplicit false
set_option exponentiation.threshold 1024
local notation "m" => Chart.m
variable {x y z : ℝ}

theorem decay (hz : 0 ≤ z) (hu : z ≤ 3/4) : z^m ≤ 1/10^80 := calc
  _ ≤ (3/4:ℝ)^m := Real.rpow_le_rpow hz hu Chart.m_pos.le
  _ ≤ (3/4:ℝ)^(700:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (by linarith only [Chart.m_bounds.1])
  _ ≤ _ := by norm_num

theorem J_size (j : Bool) (hx : x ∈ ends) : |J j x| ≤ 10^9 := by
  have hm := (cut hx).1.trans (cut hx).2
  have hb : ∀ z ∈ uIoc L x, ‖G j x z‖ ≤ 10^9 := by
    intro z hz
    have he : z ∈ Icc L x := uIcc_of_le hm ▸ uIoc_subset_uIcc hz
    have hp : (z/x)^m ≤ 1 := Real.rpow_le_one (div_nonneg (EllipseRef.L_pos.le.trans he.1) (pos hx).le)
      ((div_le_one (pos hx)).mpr he.2) Chart.m_pos.le
    exact (G_bound j hx he).trans (by linarith only [hp])
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm)] at hi
  exact hi.trans (by linarith only [EllipseRef.L_pos,hx.2])

private theorem tail (j : Bool) (hx : x ∈ ends) :
    |∫ z in L..3*x/4, G j x z| ≤ 1/10^71 := by
  have hb : ∀ z ∈ uIoc L (3*x/4), ‖G j x z‖ ≤ 1/10^71 := by
    intro z hz
    have he : z ∈ Icc L (3*x/4) := uIcc_of_le (cut hx).1 ▸ uIoc_subset_uIcc hz
    have hd : z/x ≤ 3/4 := (div_le_iff₀ (pos hx)).mpr (by linarith only [he.2])
    have hp := decay (div_nonneg (EllipseRef.L_pos.le.trans he.1) (pos hx).le) hd
    exact (G_bound j hx ⟨he.1,he.2.trans (cut hx).2⟩).trans (by linarith only [hp])
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cut hx).1)] at hi
  exact hi.trans (by linarith only [EllipseRef.L_pos,hx.2])

theorem f_cont (j : Bool) (hx : x ∈ ends) : ContinuousOn (f j x) (Icc (0:ℝ) 1) := by
  intro s hs
  have hp := EllipseRef.L_pos.trans_le ((cut hx).1.trans (line_mem hx hs).1)
  have hd := (G_cont j (pos hx) hp).comp (show ContinuousAt (line x) s by unfold line; fun_prop)
  exact (hd.const_mul _).continuousWithinAt

theorem truncated (j : Bool) (hx : x ∈ ends) :
    |(∫ s in (0:ℝ)..1, f j x s)-J j x| ≤ 1/10^71 := by
  have hi {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : IntervalIntegrable (G j x) volume y z :=
    ContinuousOn.intervalIntegrable fun _ hu =>
      (G_cont j (pos hx) ((lt_min hy hz).trans_le hu.1)).continuousWithinAt
  have hm := EllipseRef.L_pos.trans_le (cut hx).1
  have he : (∫ s in (0:ℝ)..1, f j x s) = ∫ z in 3*x/4..x, G j x z := by
    have hu := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1) (G j x) (3*x/4-x) x
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at hu
    rw [show x+(3*x/4-x)=3*x/4 by ring] at hu
    unfold f line
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_symm x (3*x/4)]
    linarith only [hu]
  rw [he,J,← intervalIntegral.integral_add_adjacent_intervals (hi EllipseRef.L_pos hm) (hi hm (pos hx)),
    sub_add_eq_sub_sub_swap,sub_self,zero_sub,abs_neg]
  exact tail j hx

end
end PeakEarly.Verify.Ell
