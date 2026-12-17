import Quartic75.Full.FOLevelBounds
import Quartic75.Full.FOTable

/-! # Bounds from integer majorants for local level polynomials -/
namespace Full75.Level
open MidChord CertReal Set
noncomputable section
set_option autoImplicit false
variable {p : Rows} {N D : ℕ} {w j : ℝ}

theorem wide_abs (hw : w ∈ wide) : |w| ≤ 1 := by rw [abs_of_nonneg hw.1]; exact hw.2

theorem Major.real_size {u : ℝ → ℝ} {C : ℝ} (h : Major u C) (hw : w ∈ wide) : Size C u w := by
  obtain ⟨d,hd,hv⟩ := h.has (wide_abs hw)
  constructor
  · linarith only [hv,abs_nonneg d]
  · rw [hd.deriv]; linarith only [hv,abs_nonneg (u w)]

theorem major_N (h : wt p ≤ (N:ℤ)*S) (hj : |j| ≤ 1) : Major (val p j) (N:ℝ) :=
  major_of p hj (by exact_mod_cast h)

theorem major_D (h : (10:ℤ)^D*wt p ≤ S) (hj : |j| ≤ 1) : Major (val p j) (1/10^D) := by
  have ha : (10:ℝ)^D*(wt p:ℝ) ≤ S := by exact_mod_cast h
  apply major_of p hj
  rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
  rwa [mul_comm]

theorem label_smooth (p : Rows) : ContDiff ℝ 2 (val p 0) :=
  (smooth p).comp (contDiff_const.prodMk contDiff_id)

private theorem norm_at (hw : w ∈ wide) (h : (10:ℤ)^D*Poly.wt (atT p 0) ≤ S) :
    |val p 0 w| ≤ 1/10^D := by
  have ha : (10:ℝ)^D*(Poly.wt (atT p 0):ℝ) ≤ S := by exact_mod_cast h
  have he : val p 0 w = Poly.ev (atT p 0) w/(S:ℝ) := by simpa using val_at p 0 w
  rw [he,abs_div,abs_of_pos Sp,div_le_div_iff₀ Sp (by positivity),one_mul]
  have hv := mul_le_mul_of_nonneg_left (Poly.bound (atT p 0) (wide_abs hw)) (show 0 ≤ (10:ℝ)^D by positivity)
  rw [mul_comm]
  exact hv.trans ha

theorem size_at (hw : w ∈ wide) (h : (10:ℤ)^D*Poly.wt (atT p 0) ≤ S)
    (hd : (10:ℤ)^D*Poly.wt (atT (dy p) 0) ≤ S) : Size (1/10^D) (val p 0) w := by
  refine ⟨norm_at hw h,?_⟩
  rw [(val_dy p 0 w).deriv]
  exact norm_at hw hd

theorem lower_at (hw : w ∈ wide)
    (h : S ≤ (10:ℤ)^D*((atT p 0).headD 0 - Poly.wt (atT p 0).tail)) :
    1/10^D ≤ val p 0 w := by
  have ha : (S:ℝ) ≤ (10:ℝ)^D*((atT p 0).headD 0 - (Poly.wt (atT p 0).tail:ℝ)) := by exact_mod_cast h
  have he : val p 0 w = Poly.ev (atT p 0) w/(S:ℝ) := by simpa using val_at p 0 w
  have hb (x : Poly.P) : (x.headD 0:ℝ) - (Poly.wt x.tail:ℝ) ≤ Poly.ev x w := by
    cases x with
    | nil => norm_num [Poly.ev,Poly.wt]
    | cons c q =>
      change (c:ℝ) - (Poly.wt q:ℝ) ≤ c+w*Poly.ev q w
      have hf := (abs_mul w (Poly.ev q w)).le.trans
        (mul_le_mul (wide_abs hw) (Poly.bound q (wide_abs hw)) (abs_nonneg _) (by norm_num))
      linarith only [(abs_le.mp hf).1]
  rw [he,div_le_div_iff₀ (by positivity) Sp,one_mul,mul_comm]
  exact ha.trans (mul_le_mul_of_nonneg_left (hb _) (by positivity))

end
end Full75.Level
