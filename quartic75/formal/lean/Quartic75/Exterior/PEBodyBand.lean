import Quartic75.Exterior.PEBodyBasic
import Quartic75.Exterior.PEMassDiff

/-! # The two regimes for the U radical -/
namespace PeakEarly
open Quartic75 Set Body
noncomputable section
set_option autoImplicit false
variable {F z v s : ℝ}

private lemma concave (F : ℝ) (hz : 0 < z) (hv : 0 < v) (hs : s ∈ Icc (0:ℝ) 1) :
    s*rad F z +(1-s)*rad F v ≤ rad F (s*z+(1-s)*v) := by
  have h := k_chord F hz hv hs
  unfold rad
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right Dyadic.ChordForm.delta_pos]
  linarith only [h]

private lemma zrad (h : Good F) : (3/10:ℝ)^2 ≤ rad F (Z F) := by
  have hh := h.wallU_l
  rw [← h.uAbs_Z] at hh
  have hp : 0 < rad F (Z F) := Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) hh)
  have hu : (uAbs F (Z F))^2 = rad F (Z F) := Real.sq_sqrt hp.le
  nlinarith only [hh,hu]

theorem Good.Ym_uAbs (h : Good F) : 1/100 ≤ uAbs F Ym :=
  (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt (ym_rad h))

theorem Good.patch_u (h : Good F) (hz : z ∈ Icc (Z F) Ym) : 1/100 ≤ uAbs F z := by
  have hm := h.ZY.trans h.yr_gt
  obtain ⟨s,hs,he⟩ := interpolate hm hz
  have h1 := concave F h.Zp (h.Zp.trans hm) hs
  rw [← he] at h1
  have hh : (1/100:ℝ)^2 ≤ rad F z := by
    linarith only [h1,mul_le_mul_of_nonneg_left (zrad h) hs.1,
      mul_le_mul_of_nonneg_left (ym_rad h) (sub_nonneg.mpr hs.2),hs.1]
  exact (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt hh)

theorem Good.low_u (h : Good F) (hs : s ∈ Icc (0:ℝ) 1) : 3/10*s ≤ uAbs F (lowZ F s) := by
  have ht : s^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩
  have h1 := concave F h.Zp h.turns.pos ht
  rw [show s^2*Z F+(1-s^2)*a F = lowZ F s by unfold lowZ; ring,
    show rad F (a F)=0 by simp only [rad,h.turns.lo,sub_self,zero_div]] at h1
  have hh : (3/10*s)^2 ≤ rad F (lowZ F s) := by
    linarith only [h1,mul_le_mul_of_nonneg_left (zrad h) ht.1]
  exact (le_of_eq (Real.sqrt_sq (mul_nonneg (by norm_num) hs.1)).symm).trans (Real.sqrt_le_sqrt hh)

end
end PeakEarly
