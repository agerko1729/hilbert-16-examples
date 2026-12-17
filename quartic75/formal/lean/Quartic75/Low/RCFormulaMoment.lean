import Quartic75.Low.RCFormulaBase
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Two consecutive moments of a positive quadratic -/
namespace EllipseRef
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {C R x t d : ℝ}

def quad (C d t : ℝ) := C + d*t^2

theorem quad_der (C d t : ℝ) : HasDerivAt (quad C d) (2*d*t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul d).const_add C).congr_deriv
  simp
  ring

theorem quad_pos (hc : 0 < C) (hx : 0 < quad C d x) (ht : t ∈ uIcc 0 x) :
    0 < quad C d t := by
  have hs : t^2 ≤ x^2 := by
    rcases le_total 0 x with h|h
    · rw [uIcc_of_le h] at ht
      exact pow_le_pow_left₀ ht.1 ht.2 _
    · rw [uIcc_of_ge h] at ht
      simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr ht.2) (neg_le_neg ht.1) 2
  unfold quad at hx ⊢
  rcases le_total 0 d with hd|hd
  · exact add_pos_of_pos_of_nonneg hc (mul_nonneg hd (sq_nonneg _))
  · linarith only [hx, mul_le_mul_of_nonpos_left hs hd]

theorem rpow_pred {x : ℝ} (hx : 0 < x) (p : ℝ) : x^p = x^(p-1:ℝ) * x := by
  rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']

/-- Integrating the derivative of t times the m-th power expresses
that moment in terms of the endpoint and the preceding moment. -/
theorem moment2_integral (hc : 0 < C) (hr : 0 < R) :
    moment2 C R = ∫ t in (0:ℝ)..1, (C+(R-C)*t^2)^Chart.m := by
  let z := quad C (R-C)
  have hz : z 1 = R := by unfold z quad; ring
  have hp (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : 0 < z t := quad_pos hc (hr.trans_eq hz.symm) ht
  have hi (p : ℝ) : IntervalIntegrable (fun t => z t ^ p) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((quad_der C (R-C) t).rpow_const (Or.inl (hp t ht).ne')).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => s*z s^Chart.m)
        ((2*Chart.m+1)*z t^Chart.m - (2*Chart.m*C)*z t^(Chart.m-1:ℝ)) t := by
    have hz' : HasDerivAt z (2*(R-C)*t) t := quad_der C (R-C) t
    apply ((hasDerivAt_id' t).mul (hz'.rpow_const (p:=Chart.m) (Or.inl (hp t ht).ne'))).congr_deriv
    change 1*z t^Chart.m + t*(2*(R-C)*t*Chart.m*z t^(Chart.m-1:ℝ)) = _
    rw [rpow_pred (hp t ht) Chart.m]
    unfold z quad
    ring
  have h₁ := (hi Chart.m).const_mul (2*Chart.m+1)
  have h₂ := (hi (Chart.m-1)).const_mul (2*Chart.m*C)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, one_mul, zero_mul, sub_zero, hz, rpow_pred hr Chart.m] at he
  unfold moment2
  apply (div_eq_iff (by linarith only [Chart.m_pos])).mpr
  change R*R^(Chart.m-1:ℝ) + 2*Chart.m*C*(∫ t in (0:ℝ)..1, z t^(Chart.m-1:ℝ)) =
    (∫ t in (0:ℝ)..1, z t^Chart.m)*(2*Chart.m+1)
  linarith only [he]

/-- The substitution t = x s retains the sign of x. -/
theorem quad_scale (C d x p : ℝ) :
    (∫ t in (0:ℝ)..x, (quad C d t/A)^p) =
      x * (∫ s in (0:ℝ)..1, (C/A + (quad C d x/A - C/A)*s^2)^p) := by
  have he (s : ℝ) : quad C d (x*s)/A = C/A + (quad C d x/A - C/A)*s^2 := by
    unfold quad
    ring
  simpa only [smul_eq_mul, mul_zero, mul_one, he] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
      (fun t => (quad C d t/A)^p) x).symm

#print axioms moment2_integral

end
end EllipseRef
