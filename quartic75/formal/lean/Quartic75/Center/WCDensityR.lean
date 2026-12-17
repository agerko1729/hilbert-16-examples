import Quartic75.Center.WCDensityK
import Quartic75.Center.WCIntegrand

/-!
# Arc density from its cleared residual

The exact radicals stay away from zero. Factoring the difference
of squares on each prescribed sign branch controls the radical
errors. Clearing both density denominators avoids differentiating
any of the polynomial approximations except the ODE solution.
-/
namespace WideChord.ArcPanel
open Quartic75 Set
noncomputable section
set_option autoImplicit false
local notation "J" => Icc (-1:ℝ) 1
local notation "H₁" => Dyadic.ChordForm.H₁
local notation "H₂" => Dyadic.ChordForm.H₂
variable {l r b ki kf t : ℝ} {pk pu pw pr : ℝ → ℝ}

private theorem radical_error {y z c : ℝ} (hy : 0 ≤ y) (hz : 1/100 ≤ z)
    (hr : |Dyadic.ChordForm.delta*y^2 - c| ≤ tol) (he : |c - Dyadic.ChordForm.delta*z^2| ≤ 10^9*tol) :
    |y-z| ≤ 10^12*tol := by
  have hl : 1/100 ≤ Dyadic.ChordForm.delta * (y+z) := by
    have hd : 1 ≤ Dyadic.ChordForm.delta := by linarith only [delta_range.1]
    have hs : 1/100 ≤ y+z := by linarith only [hy, hz]
    simpa only [_root_.one_mul] using mul_le_mul hd hs (by norm_num) Dyadic.ChordForm.delta_pos.le
  have hi := abs_sub_le (Dyadic.ChordForm.delta*y^2) c (Dyadic.ChordForm.delta*z^2)
  rw [show Dyadic.ChordForm.delta*y^2 - Dyadic.ChordForm.delta*z^2 =
    (Dyadic.ChordForm.delta * (y+z)) * (y-z) by ring,
    abs_mul, abs_of_nonneg (le_trans (by norm_num) hl)] at hi
  linarith only [hi, hr, he, tol_pos, mul_le_mul_of_nonneg_right hl (abs_nonneg (y-z))]

theorem u_error (P : ArcPanel l r ki kf pk pu pw pr) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) (ht : t ∈ J) (hi : carry b l ki ≤ 10^7*tol) :
    |pu t - u (X l r t) b| ≤ 10^12*tol := by
  have hx := ordConnected_Ioo.out hl hr (X_mem P.le ht)
  apply radical_error (P.u_pos t ht) (u_bounds hx hb).1 (P.u_res t ht)
  rw [u_sq hx hb, mul_div_cancel₀ _ Dyadic.ChordForm.delta_pos.ne']
  simpa only [add_sub_add_left_eq_sub] using P.k_error hb hl hr ht hi

theorem w_error (P : ArcPanel l r ki kf pk pu pw pr) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) (ht : t ∈ J) (hi : carry b l ki ≤ 10^7*tol) :
    |pw t - w (X l r t) b| ≤ 10^12*tol := by
  let x := X l r t
  have hx : x ∈ span := ordConnected_Ioo.out hl hr (X_mem P.le ht)
  have hy := neg_nonneg.mpr (P.w_neg t ht)
  have hz : 1/100 ≤ -w x b := by linarith only [(w_bounds hx hb).2]
  have hr' : |Dyadic.ChordForm.delta*(-pw t)^2 - (1-(Data.p:ℝ)*(1-x)-pk t)| ≤ tol := by
    rw [neg_sq]
    exact P.w_res t ht
  have he : |1-(Data.p:ℝ)*(1-x)-pk t - Dyadic.ChordForm.delta*(-w x b)^2| ≤ 10^9*tol := by
    rw [neg_sq, w_sq hx hb, mul_div_cancel₀ _ Dyadic.ChordForm.delta_pos.ne',
      sub_sub_sub_cancel_left, abs_sub_comm]
    exact P.k_error hb hl hr ht hi
  have hd := radical_error hy hz hr' he
  rw [neg_sub_neg, abs_sub_comm] at hd
  exact hd

private theorem abs_prod {u v c d : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ d) : |u*v| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

private theorem abs_diff {u v c d : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ d) : |u-v| ≤ c+d :=
  (abs_sub u v).trans (add_le_add hu hv)

theorem r_error (p : ArcPanel l r ki kf pk pu pw pr) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) (ht : t ∈ J) (hi : carry b l ki ≤ 10^7*tol) :
    |pr t - d l r * arc (X l r t) b| ≤ 10^29*tol := by
  let z := X l r t
  have hz : z ∈ span := ordConnected_Ioo.out hl hr (X_mem p.le ht)
  have hz' : 1/10 ≤ z := by linarith only [hz.1]
  have hk' : 1/1000 ≤ k z b := by linarith only [(k_bounds hz hb).1]
  have he : |pk t - k z b| ≤ 10^9*tol := p.k_error hb hl hr ht hi
  have hp : 1/10000 ≤ pk t := by
    have hc : 10^9*tol ≤ 1/10000 := by norm_num [tol]
    linarith only [hk', (abs_le.mp he).1, hc]
  have hd : |d l r| ≤ 1 := by
    unfold d
    exact abs_le.mpr ⟨by linarith only [p.le], by linarith only [hl.1, hr.2]⟩
  let e := z^2*pk t*pr t - d l r*(H₂ z*pu t - H₁ z*pw t)
  let c := H₂ z*u z b - H₁ z*w z b
  let v := H₂ z*(pu t - u z b) - H₁ z*(pw t - w z b)
  have hid : (z^2 * pk t * k z b) * (pr t - d l r * arc z b) =
      e * k z b + d l r*(v * k z b - c * (pk t - k z b)) := by
    have hv : z^2 * k z b * arc z b = c := by
      have hn : z^2*k z b ≠ 0 := by positivity
      exact mul_div_cancel₀ c hn
    dsimp only [e, c, v] at hv ⊢
    linear_combination -d l r * pk t * hv
  have hu : |u z b| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [(u_bounds hz hb).1], (u_bounds hz hb).2⟩
  have hw : |w z b| ≤ 1 :=
    abs_le.mpr ⟨(w_bounds hz hb).1, by linarith only [(w_bounds hz hb).2]⟩
  have hk : |k z b| ≤ 10 := by
    rw [abs_of_pos (show 0 < k z b from Real.exp_pos _)]
    linarith only [(k_bounds hz hb).2]
  have h₁ := H1_bound hz
  have h₂ := H2_bound hz
  have hc : |c| ≤ 2*10^5 := (abs_diff (abs_prod h₂ hu) (abs_prod h₁ hw)).trans_eq (by ring)
  have hv : |v| ≤ 2*10^17*tol :=
    (abs_diff (abs_prod h₂ (p.u_error hb hl hr ht hi))
      (abs_prod h₁ (p.w_error hb hl hr ht hi))).trans_eq (by ring)
  have he' : |e| ≤ tol := p.r_res t ht
  have hR : |(z^2 * pk t * k z b) * (pr t - d l r * arc z b)| ≤ 10^20*tol := by
    rw [hid]
    exact ((abs_add_le _ _).trans (add_le_add (abs_prod he' hk)
      (abs_prod hd (abs_diff (abs_prod hv hk) (abs_prod hc he))))).trans (by linarith only [tol_pos])
  have hL : 1/10^9 ≤ z^2 * pk t * k z b := by
    have hD := pow_le_pow_left₀ (by norm_num) hz' 2
    have hDP := mul_le_mul hD hp (by norm_num) (sq_nonneg z)
    calc
      1/10^9 = (1/10:ℝ)^2*(1/10000)*(1/1000) := by norm_num
      _ ≤ _ := mul_le_mul hDP hk' (by norm_num) (le_trans (by norm_num) hDP)
  rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hL)] at hR
  change |pr t - d l r * arc z b| ≤ _
  linarith only [hR, mul_le_mul_of_nonneg_right hL (abs_nonneg (pr t - d l r * arc z b))]

#print axioms r_error

end
end WideChord.ArcPanel
