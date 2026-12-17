import Quartic75.Medium.MCDensityK

/-!
# Clearing the two denominators in the chord density

In the difference of the two cleared equations the wall numerator
cancels. Thus one only needs bounds for the two coefficients of
the radicals and a lower bound for the product of the denominators.
-/
namespace MidChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

local notation "H₁" => Dyadic.ChordForm.H₁
local notation "H₂" => Dyadic.ChordForm.H₂
variable {a0 b t x : ℝ} {pk pu pw pr : ℝ → ℝ}

theorem residual_exact (hx : x ∈ domain) (b : ℝ) :
    residual x (k x b) (u x b) (w x b) (R x b) = 0 := by
  have hq := (Q_pos hx).ne'
  have hk := (K_pos hx).ne'
  have hh : k x b ≠ 0 := Real.exp_ne_zero _
  have hm := Chart.m_pos.ne'
  have hf : Dyadic.ChordForm.wallF x =
      (Chart.m * (Dyadic.ChordForm.E (Q x) (Dyadic.ChordForm.wallU x)
        (Dyadic.ChordForm.wallW x) - Data.g * K x) - Aux.T x) / (Q x * K x) := rfl
  unfold residual R den num df Dyadic.ChordForm.dzCoeff
  rw [hf]
  field_simp
  ring

private theorem abs_prod {u v c d : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ d) : |u*v| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

private theorem abs_diff {u v c d : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ d) : |u-v| ≤ c+d :=
  (abs_sub u v).trans (add_le_add hu hv)

private theorem den_lower (hx : x ∈ domain) : 1/10^4 ≤ den x := by
  have hq := pow_le_pow_left₀ (by norm_num) (Q_bounds hx).1 2
  have hk := pow_le_pow_left₀ (by norm_num) (K_bounds hx).1 2
  have hm : 1 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  unfold den
  calc
    1/10^4 = 1*(1/10:ℝ)^2*(1/10)^2 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul hm hq (by norm_num) Chart.m_pos.le)
      hk (by norm_num) (mul_nonneg Chart.m_pos.le (sq_nonneg _))

private theorem factor_bound (hx : x ∈ domain) : |2*x*Chart.m*(K x)^2| ≤ 2000 := by
  have hm : |Chart.m| ≤ 1000 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
  have hp : |2*x| ≤ 2 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hk : |(K x)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (K_pos hx).le (K_bounds hx).2
  exact (abs_prod (abs_prod hp hm) hk).trans_eq (by norm_num)

theorem Approx.r_error_of_coeff (P : Approx a0 b pk pu pw pr) (ht : t ∈ Icc (-1:ℝ) 1)
    (h₁ : |H₁ (Q (X a0 b t))| ≤ 10^5) (h₂ : |H₂ (Q (X a0 b t))| ≤ 10^5) :
    |pr t - R (X a0 b t) b| ≤ 10^24*tol := by
  let x := X a0 b t
  have hx : x ∈ domain := X_mem P.ha P.hb ht
  let e := residual x (pk t) (pu t) (pw t) (pr t)
  let c := H₁ (Q x)*w x b - H₂ (Q x)*u x b
  let d := H₁ (Q x)*(pw t - w x b) - H₂ (Q x)*(pu t - u x b)
  have hid : (den x * pk t * k x b) * (pr t - R x b) =
      e * k x b - (2*x*Chart.m*(K x)^2)*(d * k x b - c * (pk t - k x b)) := by
    have hv := residual_exact hx b
    dsimp only [e, c, d, residual] at hv ⊢
    linear_combination -pk t * hv
  have hu : |u x b| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [(u_bounds hx P.hb).1], (u_bounds hx P.hb).2⟩
  have hw : |w x b| ≤ 1 :=
    abs_le.mpr ⟨(w_bounds hx P.hb).1, by linarith only [(w_bounds hx P.hb).2]⟩
  have hk : |k x b| ≤ 1 := by
    rw [abs_of_pos (show 0 < k x b from Real.exp_pos _)]
    exact (k_bounds hx P.hb).2
  have hc : |c| ≤ 2*10^5 := (abs_diff (abs_prod h₁ hw) (abs_prod h₂ hu)).trans_eq (by ring)
  have hd : |d| ≤ 2*10^11*tol :=
    (abs_diff (abs_prod h₁ (P.w_error ht)) (abs_prod h₂ (P.u_error ht))).trans_eq (by ring)
  have he : |e| ≤ tol := P.r_res t ht
  have hr : |(den x * pk t * k x b) * (pr t - R x b)| ≤ 10^17*tol := by
    rw [hid]
    exact (abs_diff (abs_prod he hk) (abs_prod (factor_bound hx)
      (abs_diff (abs_prod hd hk) (abs_prod hc (P.k_error ht))))).trans (by linarith only [tol_pos])
  have hl : 1/10^7 ≤ den x * pk t * k x b := by
    have hD := den_lower hx
    have hP := P.k_lower ht
    have hK := (k_bounds hx P.hb).1
    have hDP := mul_le_mul hD hP (by norm_num) (le_trans (by norm_num) hD)
    calc
      1/10^7 = (1/10^4:ℝ)*(1/100)*(1/10) := by norm_num
      _ ≤ _ := mul_le_mul hDP hK (by norm_num) (le_trans (by norm_num) hDP)
  rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hl)] at hr
  change |pr t - R x b| ≤ _
  linarith only [hr, mul_le_mul_of_nonneg_right hl (abs_nonneg (pr t - R x b))]

#print axioms residual_exact
#print axioms Approx.r_error_of_coeff

end
end MidChord
