import Quartic75.Exterior.PECrestBase
import Quartic75.Late.LLArcBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform bounds near the upper turn -/
namespace PeakEarly.Crest
noncomputable section
open Quartic75 Set
set_option autoImplicit false
local notation "m" => Chart.m
variable {x y s : ℝ}

private theorem log_diff (hx : x ∈ box) (hy : y ∈ box) :
    Real.log x-Real.log y ≤ (x-y)/y := by
  have hp := box_pos hx
  have hq := box_pos hy
  rw [← Real.log_div hp.ne' hq.ne',sub_div,div_self hq.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hp hq)

private theorem exp_bound (hx : x ∈ box) (hy : y ∈ box) :
    Real.exp (m*(Real.log x-Real.log y)) ≤ 30 := by
  have hh : (x-y)/y ≤ 3/1000 :=
    (div_le_iff₀ (box_pos hy)).mpr (by linarith only [hx.2,hy.1])
  have hg : m*(Real.log x-Real.log y) ≤ 3 :=
    (mul_le_mul_of_nonneg_left ((log_diff hx hy).trans hh) Chart.m_pos.le).trans
      (by linarith only [Chart.m_bounds.2])
  calc
    _ ≤ Real.exp 3 := Real.exp_le_exp.mpr hg
    _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3).trans (by norm_num)

theorem P_pos (x : ℝ) : 0 < P x := Real.exp_pos _
theorem P_bound (hz : x ∈ box) : 1/30 ≤ P x ∧ P x ≤ 30 := by
  have hh := exp_bound (x_mem A_band) hz
  rw [show m*(Real.log A-Real.log x) = -(m*(Real.log x-Real.log A)) by ring,
    Real.exp_neg,← one_div] at hh
  change 1/P x ≤ 30 at hh
  exact ⟨by linarith only [(div_le_iff₀ (P_pos x)).mp hh],exp_bound hz (x_mem A_band)⟩

theorem E_pos (x s : ℝ) : 0 < E x s := Real.exp_pos _
theorem E_bound (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : |E x s| ≤ 30 := by
  rw [abs_of_pos (E_pos _ _)]
  exact exp_bound (x_mem hx) (z_mem hx hs)

theorem D_bound (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : |D x s| ≤ 10^5 := by
  by_cases h0 : s = 0
  · simp [D,h0]
  have hz := z_mem hx hs
  have hp := box_pos hz
  have hq := E_pos x s
  have he : 1 ≤ E x s := Real.one_le_exp_iff.mpr
    (mul_nonneg Chart.m_pos.le (sub_nonneg.mpr (Real.log_le_log hp (z_seg hx hs).2)))
  have hu : (x-z x s)/z x s ≤ 2*s^2 := by
    rw [div_le_iff₀ hp,show x-z x s = h x*s^2 by unfold z; ring]
    linarith only [mul_le_mul_of_nonneg_right (show h x ≤ 2*z x s by
      linarith only [(h_bounds hx).2,hz.1]) (sq_nonneg s)]
  have hd := Real.one_sub_inv_le_log_of_pos hq
  rw [show Real.log (E x s) = m*(Real.log x-Real.log (z x s)) from Real.log_exp _] at hd
  have hj : 1-(E x s)⁻¹ ≤ 2000*s^2 := calc
    _ ≤ _ := hd
    _ ≤ m*(2*s^2) := mul_le_mul_of_nonneg_left ((log_diff (x_mem hx) hz).trans hu) Chart.m_pos.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (show m ≤ 1000 by linarith only [Chart.m_bounds.2]) (sq_nonneg s)]
  have hw := mul_le_mul_of_nonneg_right hj hq.le
  rw [sub_mul,one_mul,inv_mul_cancel₀ hq.ne'] at hw
  unfold D
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (sq_nonneg s)),div_le_iff₀ (sq_pos_of_ne_zero h0)]
  linarith only [hw,sq_nonneg s,mul_le_mul_of_nonneg_right (le_of_abs_le (E_bound hx hs)) (sq_nonneg s)]

theorem ratio_bound : 1 ≤ q/delta ∧ q/delta ≤ 2 := by
  rw [le_div_iff₀ Dyadic.ChordForm.delta_pos,div_le_iff₀ Dyadic.ChordForm.delta_pos]
  constructor <;> linarith only [Peak75.q_bounds.1,Peak75.q_bounds.2,
    PKChord.delta_range.1,PKChord.delta_range.2]

theorem rad_bounds (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) :
    1/10^6 ≤ rad x s ∧ rad x s ≤ 4 := by
  have hv : |x-A| ≤ 1/10^20 := abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have he := abs_le.mp (LateChord.ArcSize.prod hv (D_bound hx hs))
  have hl : 1/10^6 ≤ h x+(x-A)*D x s := by linarith only [he.1,(h_bounds hx).1]
  have hu : h x+(x-A)*D x s ≤ 2 := by linarith only [he.2,(h_bounds hx).2]
  have hp : 0 ≤ q/delta := by linarith only [ratio_bound.1]
  unfold rad
  exact ⟨by linarith only [mul_le_mul ratio_bound.1 hl (by norm_num) hp],
    by linarith only [mul_le_mul ratio_bound.2 hu (by linarith only [hl]) (by norm_num)]⟩

#print axioms rad_bounds
end
end PeakEarly.Crest
