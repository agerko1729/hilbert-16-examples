import Quartic77.Upper.Full.Integral

namespace Full77.Upper
open CertReal MeasureTheory Set
noncomputable section
set_option autoImplicit false

variable {w C : ℝ}

lemma integral_log {f : ℝ → ℝ} (hf : Continuous f)
    (hw : 0 < w) (hL : 1/10^5000 ≤ w) (hR : w ≤ 1)
    (hC : 0 ≤ C) (he : ∀ x ∈ span, |f x| ≤ C/(|x|+w)) :
    |∫ x in (-1:ℝ)..1, f x| ≤ 100000*C := by
  let g := fun x : ℝ => C/(|x|+w)
  have hg : Continuous g := continuous_const.div (continuous_abs.add continuous_const)
    (fun x => (add_pos_of_nonneg_of_pos (abs_nonneg x) hw).ne')
  have hint : (∫ x in (0:ℝ)..1, g x) = C*(Real.log (1+w)-Real.log w) := by
    have hd (x : ℝ) (hx : x∈uIcc (0:ℝ) 1) :
        HasDerivAt (fun t => C*Real.log (t+w)) (g x) x := by
      rw [uIcc_of_le zero_le_one] at hx
      have hn := (add_pos_of_nonneg_of_pos hx.1 hw).ne'
      apply ((((hasDerivAt_id' x).add_const w).log hn).const_mul C).congr_deriv
      unfold g
      rw [abs_of_nonneg hx.1]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _),zero_add]
    ring
  have hsym : (∫ x in (-1:ℝ)..0, g x) = ∫ x in (0:ℝ)..1, g x := by
    have e := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=1) g
    simp only [neg_zero,g,abs_neg] at e
    exact e.symm
  have hlow : -45000 ≤ Real.log w := by
    have h := Real.log_le_log (by positivity : 0 < (1:ℝ)/10^5000) hL
    rw [one_div,Real.log_inv,Real.log_pow,Nat.cast_ofNat] at h
    have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
    linarith only [h,h₁]
  have hu := (intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=f) (by norm_num : (-1:ℝ) ≤ 1)).trans
    (intervalIntegral.integral_mono_on (by norm_num) (hf.abs.intervalIntegrable _ _) (hg.intervalIntegrable _ _) he)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0)
    (hg.intervalIntegrable 0 1),hsym,hint] at hu
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+w by linarith only [hw])
  have h₁ : Real.log (1+w)-Real.log w ≤ 50000 := by linarith only [h,hR,hlow]
  linarith only [hu,mul_le_mul_of_nonneg_left h₁ hC]

end
end Full77.Upper
