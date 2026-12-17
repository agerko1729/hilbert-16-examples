import Quartic75.Exterior.PECrestTangent

/-! # The derivative at the ellipse equals the rational integral -/
namespace PeakEarly.Crest
noncomputable section
open Quartic75 Set MeasureTheory
set_option autoImplicit false

private theorem target_cont {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousAt target s := by
  have hz := box_pos (z_mem A_band hs)
  have hh : ContinuousAt (z A) s := (z_der_s _ _).continuousAt
  unfold target H₂ Dyadic.ChordForm.H
  fun_prop (disch := positivity)

theorem deriv_eq : deriv J A = ∫ s in (0:ℝ)..1, target s := by
  have hu (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) := exact_smooth (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hs)
  have hd : IntervalIntegrable (deriv exactTerm) volume 0 1 :=
    ContinuousOn.intervalIntegrable fun s hs =>
      ((hu s hs).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
  have hg : IntervalIntegrable target volume 0 1 :=
    ContinuousOn.intervalIntegrable fun s hs =>
      (target_cont (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hs)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
    (hu s hs).differentiableAt_one.hasDerivAt) hd
  simp only [exactTerm,one_pow,sub_self,zero_mul,mul_zero] at he
  rw [(der A_band).deriv]
  calc
    _ = ∫ s in (0:ℝ)..1, target s-deriv exactTerm s := by
      simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun _ hs => eq_sub_of_add_eq (at_ref hs))
    _ = _ := by rw [intervalIntegral.integral_sub hg hd,he,sub_zero]

theorem top_eq : top = -2/q * deriv J A := by
  let g := fun u => H₂ (EllipseRef.zu u)/(q*(EllipseRef.zu u)^2)
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) g v
  simp only [smul_eq_mul,mul_zero,mul_one] at hs
  change -2*(∫ u in (0:ℝ)..v, g u) = _
  rw [← hs,deriv_eq,← mul_assoc,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [target,g,z_ref,div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms top_eq
end
end PeakEarly.Crest
