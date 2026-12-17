import Quartic75.Medium.MCDensityBase
import Quartic75.Medium.MCIntegrandBase

/-!
# From the ODE and square residuals to pointwise errors

Division by the exact positive solution cancels the homogeneous
part of the equation. The two radical errors are then linear in
the square residuals because the signs are fixed on the arc.
-/
namespace MidChord.Approx
open Quartic75 Dyadic Set
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (-1:ℝ) 1
variable {a0 b t : ℝ} {pk pu pw pr : ℝ → ℝ}

private theorem div_bound {d x y c : ℝ} (hd : 0 < d) (hy : d ≤ y) (hx : |x| ≤ c) :
    |x/y| ≤ c/d := by
  rw [abs_div, abs_of_pos (hd.trans_le hy)]
  exact div_le_div₀ ((abs_nonneg x).trans hx) hx hd hy

theorem k_error (P : Approx a0 b pk pu pw pr) (ht : t ∈ J) :
    |pk t - k (X a0 b t) b| ≤ 10^3*tol := by
  let z := X a0 b
  let F := fun s => pk s / k (z s) b
  let G := fun s =>
    (Q (z s)*deriv pk s - Chart.m*z s*(b-a0)*pk s) / (Q (z s)*k (z s) b)
  have hx (s : ℝ) (hs : s ∈ J) : z s ∈ domain := X_mem P.ha P.hb hs
  have hk (s : ℝ) : 0 < k (z s) b := Real.exp_pos _
  have hd (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt F (G s) J s := by
    have he : HasDerivAt (fun v => k (z v) b)
        (2*Chart.m*z s / Q (z s)*k (z s) b*((b-a0)/2)) s :=
      (kx_der (hx s hs) P.hb).comp s (X_der a0 b s)
    apply HasDerivAt.hasDerivWithinAt
    apply ((P.dk s).hasDerivAt.div he (hk s).ne').congr_deriv
    have hq := (Q_pos (hx s hs)).ne'
    have hn := (hk s).ne'
    dsimp only [G]
    field_simp
  have hg (s : ℝ) (hs : s ∈ J) : ‖G s‖ ≤ 100*tol := by
    have hq := (Q_bounds (hx s hs)).1
    have hv := (k_bounds (hx s hs) P.hb).1
    have hl := mul_le_mul hq hv (by norm_num) (Q_pos (hx s hs)).le
    change |G s| ≤ _
    exact (div_bound (by norm_num) hl (P.ode s hs)).trans_eq (by ring)
  have hone : (1:ℝ) ∈ J := by norm_num
  have hF : |F t - F 1| ≤ 200*tol := by
    have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hg (convex_Icc _ _) hone ht
    simp only [Real.norm_eq_abs] at hv
    have hu : |t-1| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    exact (hv.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) tol_pos.le))).trans_eq
      (by ring)
  have hi : |F 1 - 1| ≤ 10*tol := by
    dsimp only [F, z]
    rw [X_right, k_init P.hb]
    have hh := (K_pos (right_sub P.hb)).ne'
    rw [show pk 1 / K b - 1 = (pk 1 - K b) / K b by field_simp]
    exact (div_bound (by norm_num) (K_bounds (right_sub P.hb)).1 P.ini).trans_eq (by ring)
  have hh : |F t - 1| ≤ 10^3*tol := by
    linarith only [abs_sub_le (F t) (F 1) 1, hF, hi, tol_pos]
  have he : pk t - k (z t) b = (F t - 1)*k (z t) b := by
    dsimp only [F]
    rw [sub_mul, div_mul_cancel₀ _ (hk t).ne', _root_.one_mul]
  change |pk t - k (z t) b| ≤ _
  rw [he, abs_mul, abs_of_pos (hk t)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (k_bounds (hx t ht) P.hb).2).trans hh

theorem k_lower (P : Approx a0 b pk pu pw pr) (ht : t ∈ J) : 1/100 ≤ pk t := by
  have hl := (k_bounds (X_mem P.ha P.hb ht) P.hb).1
  have he := (abs_le.mp (P.k_error ht)).1
  have hc : 10^3*tol ≤ 1/100 := by norm_num [tol]
  linarith only [hl, he, hc]

private theorem radical_error {y z c : ℝ} (hy : 0 ≤ y) (hz : 1/100 ≤ z)
    (hr : |ChordForm.delta*y^2 - c| ≤ tol) (he : |c - ChordForm.delta*z^2| ≤ 10^3*tol) :
    |y-z| ≤ 10^6*tol := by
  have hl : 1/100 ≤ ChordForm.delta * (y+z) := by
    have hd : 1 ≤ ChordForm.delta := by linarith only [delta_range.1]
    have hs : 1/100 ≤ y+z := by linarith only [hy, hz]
    simpa only [_root_.one_mul] using mul_le_mul hd hs (by norm_num) ChordForm.delta_pos.le
  have hi := abs_sub_le (ChordForm.delta*y^2) c (ChordForm.delta*z^2)
  rw [show ChordForm.delta*y^2 - ChordForm.delta*z^2 =
    (ChordForm.delta * (y+z)) * (y-z) by ring,
    abs_mul, abs_of_nonneg (le_trans (by norm_num) hl)] at hi
  linarith only [hi, hr, he, tol_pos, mul_le_mul_of_nonneg_right hl (abs_nonneg (y-z))]

theorem u_error (P : Approx a0 b pk pu pw pr) (ht : t ∈ J) :
    |pu t - u (X a0 b t) b| ≤ 10^6*tol := by
  have hx := X_mem P.ha P.hb ht
  apply radical_error (P.u_pos t ht) (u_bounds hx P.hb).1 (P.u_res t ht)
  rw [u_sq hx P.hb, mul_div_cancel₀ _ ChordForm.delta_pos.ne']
  simpa only [add_sub_add_left_eq_sub] using P.k_error ht

theorem w_error (P : Approx a0 b pk pu pw pr) (ht : t ∈ J) :
    |pw t - w (X a0 b t) b| ≤ 10^6*tol := by
  let x := X a0 b t
  have hx : x ∈ domain := X_mem P.ha P.hb ht
  have hy := neg_nonneg.mpr (P.w_neg t ht)
  have hz : 1/100 ≤ -w x b := by linarith only [(w_bounds hx P.hb).2]
  have hr : |ChordForm.delta*(-pw t)^2 - (1-(Data.p:ℝ)*(1-Q x)-pk t)| ≤ tol := by
    rw [neg_sq]
    exact P.w_res t ht
  have he : |1-(Data.p:ℝ)*(1-Q x)-pk t - ChordForm.delta*(-w x b)^2| ≤ 10^3*tol := by
    rw [neg_sq, w_sq hx P.hb, mul_div_cancel₀ _ ChordForm.delta_pos.ne',
      sub_sub_sub_cancel_left, abs_sub_comm]
    exact P.k_error ht
  have hd := radical_error hy hz hr he
  rw [neg_sub_neg, abs_sub_comm] at hd
  exact hd

#print axioms k_error
#print axioms w_error

end
end MidChord.Approx
