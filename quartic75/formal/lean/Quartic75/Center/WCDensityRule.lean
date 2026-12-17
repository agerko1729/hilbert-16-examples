import Quartic75.Center.WCDensityBase

/-! # The exact affine substitution and addition of panel errors -/
namespace WideChord
open Set MeasureTheory
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (-1:ℝ) 1
variable {l r u v w C : ℝ} {pr F : ℝ → ℝ}

private theorem substitute (F : ℝ → ℝ) (l r : ℝ) :
    (∫ t in (-1:ℝ)..1, d l r * F (X l r t)) = ∫ x in l..r, F x := by
  have he (t : ℝ) : (l+r)/2 + d l r*t = X l r t := by unfold d X; ring
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul, he, MidChord.X_left, MidChord.X_right] using
    intervalIntegral.smul_integral_comp_add_mul (a:=(-1:ℝ)) (b:=1) F (d l r) ((l+r)/2)

theorem panel_error (hle : l ≤ r) (hc : Continuous pr) (hf : ContinuousOn F (Icc l r))
    (he : ∀ t ∈ J, |pr t - d l r * F (X l r t)| ≤ C) :
    |(∫ x in l..r, F x) - (∫ t in (-1:ℝ)..1, pr t)| ≤ 2*C := by
  let g := fun t => d l r * F (X l r t)
  have hs : (-1:ℝ) ≤ 1 := by norm_num
  have hg : IntervalIntegrable g volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs
    exact continuousOn_const.mul (hf.comp
      (fun t _ => (MidChord.X_der l r t).continuousAt.continuousWithinAt)
      (fun _ ht => X_mem hle ht))
  have hi : |∫ t in (-1:ℝ)..1, g t - pr t| ≤ C * |(1:ℝ)-(-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => g t - pr t)
    intro t ht
    have ht' : t ∈ J := (uIcc_of_le hs) ▸ uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact he t ht'
  rw [← substitute F l r]
  change |(∫ t in (-1:ℝ)..1, g t) - (∫ t in (-1:ℝ)..1, pr t)| ≤ _
  rw [← intervalIntegral.integral_sub hg (hc.intervalIntegrable _ _)]
  exact hi.trans_eq (by norm_num; ring)

theorem panels_add {n m : ℕ} (hf : IntervalIntegrable F volume l u)
    (hg : IntervalIntegrable F volume u r)
    (hp : |(∫ x in l..u, F x) - v| ≤ (n:ℝ)*C)
    (hq : |(∫ x in u..r, F x) - w| ≤ (m:ℝ)*C) :
    |(∫ x in l..r, F x) - (v+w)| ≤ ((n+m:ℕ):ℝ)*C := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hf hg, add_sub_add_comm,
    Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hp hq)

end
end WideChord
