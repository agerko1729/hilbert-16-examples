import Quartic75.Exterior.EAFan

/-! # The fan freezes on the wall portions of the limiting contour -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Fan
variable {v : ℝ}

lemma middle (h : |v| ≤ 1) : depth false v=0 ∧ depthY false v=0 ∧ 0 ≤ fanY false v ∧ fanY false v ≤ 3 := by
  have hp : 0 ≤ 1+v := by linarith only [(abs_le.mp h).1]
  have hm : 0 ≤ 1-v := by linarith only [(abs_le.mp h).2]
  have he : fanY false v = 3*(1-v^2)^2/(1+3*v^2)^2 := by
    simp only [fanY,plus,minus,plusY,minusY,stretch_nominal,stretch_deriv_nominal,
      max_eq_left hp,max_eq_left hm]
    rw [show (1+v)^3+(1-v)^3=2*(1+3*v^2) by ring]
    field_simp
    ring
  refine ⟨?_,?_,?_,?_⟩
  · simp only [depth,ep,Bool.false_eq_true,if_false,plus,minus,stretch_nominal,max_eq_left hp,max_eq_left hm]
    ring
  · simp only [depthY,ep,Bool.false_eq_true,if_false,plusY,minusY,stretch_deriv_nominal,
      max_eq_left hp,max_eq_left hm]
    ring
  · rw [he]; positivity
  · rw [he,div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg v,sq_nonneg (v^2)]

lemma outside (h : 1 ≤ |v|) : depth false v=(|v|-1)^3 ∧
    v*depthY false v=3*|v| *(|v|-1)^2 ∧ fanY false v=0 := by
  simp only [depth,depthY,fanY,ep,Bool.false_eq_true,if_false,plus,minus,plusY,minusY,
    stretch_nominal,stretch_deriv_nominal]
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv] at h ⊢
    rw [max_eq_left (by linarith only [h] : 0 ≤ 1+v),max_eq_right (by linarith only [h] : 1-v ≤ 0)]
    refine ⟨?_,?_,?_⟩ <;> ring
  · rw [abs_of_nonpos hv] at h ⊢
    rw [max_eq_right (by linarith only [h] : 1+v ≤ 0),max_eq_left (by linarith only [h] : 0 ≤ 1-v)]
    refine ⟨?_,?_,?_⟩ <;> ring

lemma depth_pos (v : ℝ) : 0 ≤ depth false v := by
  rcases le_total |v| 1 with h | h
  · rw [(middle h).1]
  · rw [(outside h).1]
    exact pow_nonneg (sub_nonneg.mpr h) _

lemma depth_slope (v : ℝ) : 0 ≤ v*depthY false v := by
  rcases le_total |v| 1 with h | h
  · rw [(middle h).2.1,mul_zero]
  · rw [(outside h).2.1]; positivity

lemma strong (h : 3/10 ≤ depth false v) : 2 ≤ v*depthY false v ∧ fanY false v=0 := by
  have hh : 1 ≤ |v| := by
    by_contra! hn
    linarith only [(middle hn.le).1,h]
  obtain ⟨hd,he,hy⟩ := outside hh
  rw [hd] at h
  have hg : 65/100 ≤ |v|-1 := by
    by_contra! hn
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hh) hn.le 3,h]
  refine ⟨?_,hy⟩
  rw [he]
  nlinarith only [h,hg]

lemma turn (v : ℝ) : |v*fanY false v| ≤ 3 := by
  rcases le_total |v| 1 with h | h
  · rw [abs_mul,abs_of_nonneg (middle h).2.2.1]
    exact (mul_le_of_le_one_left (middle h).2.2.1 h).trans (middle h).2.2.2
  · rw [(outside h).2.2]; norm_num

end Fan

end
end Annular75
