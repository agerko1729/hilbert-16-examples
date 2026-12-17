import Quartic75.Medium.MCDensityR
import Quartic75.Medium.MCIntegralValue
import Quartic75.Medium.MCIntegrand

/-!
# Error in the integral of a certified density

The terminal ODE discrepancy controls the displacement of the
left endpoint through the logarithmic height and the lower
bound on the wall slope. The exact change of variables on
the resulting interval uses the derivative (b - a0) / 2.
-/
namespace MidChord.Approx
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (-1:ℝ) 1
variable {a0 b t : ℝ} {pk pu pw pr : ℝ → ℝ}

private theorem log_lip {x y : ℝ} (hx : 1/10 ≤ x) (hy : 1/10 ≤ y) :
    |Real.log x - Real.log y| ≤ 10*|x-y| := by
  have aux {x y : ℝ} (hx : 1/10 ≤ x) (hy : 1/10 ≤ y) :
      Real.log x - Real.log y ≤ 10*|x-y| := by
    have hp : 0 < x := by linarith only [hx]
    have hq : 0 < y := by linarith only [hy]
    rw [← Real.log_div hp.ne' hq.ne']
    calc
      _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/(1/10) := div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hy
      _ = _ := by ring
  have ha := aux hy hx
  rw [abs_sub_comm y x] at ha
  exact abs_le.mpr ⟨by linarith only [ha], aux hx hy⟩

theorem endpoint (P : Approx a0 b pk pu pw pr) : |A b - a0| ≤ 10^8*tol := by
  have hk := P.k_error (show (-1:ℝ) ∈ J by norm_num)
  rw [X_left, abs_sub_comm] at hk
  have hv : |k a0 b - K a0| ≤ 10^4*tol := by
    linarith only [abs_sub_le (k a0 b) (pk (-1)) (K a0), hk, P.term, tol_pos]
  have hh := log_lip (k_bounds (left_sub P.ha) P.hb).1 (K_bounds (left_sub P.ha)).1
  have he : Real.log (k a0 b) - Real.log (K a0) = Chart.m * (f b - f a0) := by
    rw [k, Real.log_exp]
    change _ = Chart.m * (f b - (Real.log (Q a0) + Real.log (K a0) / Chart.m))
    have hm := Chart.m_pos.ne'
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos Chart.m_pos] at hh
  have ha := left_inverse (av P.hb) P.ha
  rw [a_eq P.hb] at ha
  have hm : 1 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  linarith only [ha, hh, hv, mul_le_mul_of_nonneg_right hm (abs_nonneg (f b - f a0))]

theorem r_error (P : Approx a0 b pk pu pw pr) (ht : t ∈ J) :
    |pr t - R (X a0 b t) b| ≤ 10^24*tol := by
  have hx := X_mem P.ha P.hb ht
  exact P.r_error_of_coeff ht (H1_bound hx) (H2_bound hx)

private theorem shift (P : Approx a0 b pk pu pw pr) :
    |I b - (∫ x in a0..b, R x b)| ≤ 10^20*tol := by
  have ha := left_sub (av P.hb)
  have hz := left_sub P.ha
  have he := intervalIntegral.integral_add_adjacent_intervals (R_integrable P.hb ha hz)
    (R_integrable P.hb hz (right_sub P.hb))
  rw [value P.hb, ← he, add_sub_cancel_right]
  have hs : uIoc (A b) a0 ⊆ domain := uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset ha hz)
  have hi : |∫ x in A b..a0, R x b| ≤ 10^12 * |a0 - A b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x => R x b)
      (fun x hx => R_bound (hs hx) P.hb)
  rw [abs_sub_comm a0] at hi
  linarith only [hi, P.endpoint]

private theorem substitute (a0 b : ℝ) :
    (b-a0)/2 * (∫ t in (-1:ℝ)..1, R (X a0 b t) b) = ∫ x in a0..b, R x b := by
  have he (t : ℝ) : (a0+b)/2 + (b-a0)/2*t = X a0 b t := by unfold X; ring
  simpa only [smul_eq_mul, he, X_left, X_right] using
    intervalIntegral.smul_integral_comp_add_mul (a:=(-1:ℝ)) (b:=1) (fun x => R x b)
      ((b-a0)/2) ((a0+b)/2)

private theorem density_integral (P : Approx a0 b pk pu pw pr) :
    |(∫ x in a0..b, R x b) - (b-a0)/2 * (∫ t in (-1:ℝ)..1, pr t)| ≤ 2*10^24*tol := by
  let g := fun t => R (X a0 b t) b
  have hs : (-1:ℝ) ≤ 1 := by norm_num
  have hg : IntervalIntegrable g volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs
    exact (R_cont P.hb).comp (fun t _ => (X_der a0 b t).continuousAt.continuousWithinAt)
      (fun _ ht => X_mem P.ha P.hb ht)
  have hi : |∫ t in (-1:ℝ)..1, g t - pr t| ≤ 10^24*tol * |(1:ℝ)-(-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => g t - pr t)
    intro t ht
    have ht' : t ∈ J := (uIcc_of_le hs) ▸ uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact P.r_error ht'
  have ha : |(b-a0)/2| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [left_lt P.ha P.hb], by linarith only [P.ha.1, P.hb.2]⟩
  rw [← substitute a0 b, ← mul_sub, abs_mul]
  change |(b-a0)/2| * |(∫ t in (-1:ℝ)..1, g t) - (∫ t in (-1:ℝ)..1, pr t)| ≤ _
  rw [← intervalIntegral.integral_sub hg (P.cr.intervalIntegrable _ _)]
  calc
    _ ≤ |∫ t in (-1:ℝ)..1, g t - pr t| := mul_le_of_le_one_left (abs_nonneg _) ha
    _ ≤ _ := hi.trans_eq (by norm_num; ring)

/-- The four certified residuals and the two endpoint tests suffice
to approximate the original chord integral with this absolute error. -/
theorem bound (P : Approx a0 b pk pu pw pr) :
    |I b - (b-a0)/2 * (∫ t in (-1:ℝ)..1, pr t)| ≤ 1/10^200 := by
  calc
    _ ≤ |I b - (∫ x in a0..b, R x b)| +
        |(∫ x in a0..b, R x b) - (b-a0)/2 * (∫ t in (-1:ℝ)..1, pr t)| := abs_sub_le _ _ _
    _ ≤ 10^20*tol + 2*10^24*tol := add_le_add (shift P) (density_integral P)
    _ ≤ _ := by norm_num [tol]

#print axioms endpoint
#print axioms bound

end
end MidChord.Approx
