import Quartic75.Exterior.PEPanelEllipsePoint
import Quartic75.Exterior.PEPanelEllipseRatio
import Quartic75.Exterior.PEBodyRef

/-! # From polynomial residuals to the two normalized ellipse terms -/
namespace PeakEarly.Verify
noncomputable section
open Quartic75 LateChord.ArcSize
set_option autoImplicit false
local notation "m" => Chart.m
variable {x F : ℝ}

namespace Ell

theorem mass (j : Bool) (hx : x ∈ ends) {jf v : ℝ} (p : Sum (curve j x) jf v) :
    |v-J j x| ≤ 1/10^69 := by
  have he := p.error (ordered j hx) (f_cont j hx) (point j hx) (by norm_num)
  exact (abs_sub_le v (∫ s in (0:ℝ)..1, f j x s) (J j x)).trans
    (by linarith only [he,truncated j hx])

theorem weight_at (h : Good F) : weight F = (Z F)^m*(-K (l F)) := by
  rw [←weight_eq F h.Zp,h.kAt_Z]

theorem k_one (h : Good F) : 1 ≤ -K (l F) := (Locate.kl ⟨h.left.1.le,h.left.2.le⟩).1.le

theorem base_eq (h : Good F) : base F = J false (Z F)/(-K (l F)) := by
  rw [base,weight_at h,J_eq false (Z_mem h)]
  simp only [raw,Bool.false_eq_true,if_false,div_eq_mul_inv,mul_inv_rev]
  ring

theorem jump_eq (h : Good F) :
    jump F = (B (epX true)+J true Yp)*(Yp/Z F)^m/(-K (l F)) := by
  have hy := Real.rpow_pos_of_pos (pos Yp_mem) m
  have hz := Real.rpow_pos_of_pos h.Zp m
  have hk : K (l F) ≠ 0 := by linarith only [k_one h]
  rw [jump,Sp,weight_at h,Real.div_rpow (pos Yp_mem).le h.Zp.le,J_eq true Yp_mem]
  simp only [raw,if_true]
  rw [intervalIntegral.integral_sub (eU_cont.intervalIntegrable L Yp) (eW_cont.intervalIntegrable L Yp),
    show eu (epX true) = Yp^m * B (epX true) from rfl]
  field_simp
  ring

end Ell

private theorem div_error (h : Good F) {a b : ℝ} (he : |a-b| ≤ 1/10^49) :
    |a/(-K (l F))-b/(-K (l F))| ≤ 1/10^49 := by
  have hk : 0 < -K (l F) := zero_lt_one.trans_le (Ell.k_one h)
  rw [←sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  linarith only [he,Ell.k_one h]

theorem base_error {jf v : ℝ} (h : Good F) (p : Sum (baseC F) jf v) :
    |v/(-K (l F))-base F| ≤ 1/10^49 := by
  rw [Ell.base_eq h]
  exact div_error h ((Ell.mass false (Ell.Z_mem h) p).trans (by norm_num))

theorem jump_error {R jf j : ℝ} (h : Good F) (hr : Ratio F R) (p : Sum jumpC jf j) :
    |(B (epX true)+j)*R/(-K (l F))-jump F| ≤ 1/10^49 := by
  rw [Ell.jump_eq h]
  apply div_error h
  have hv := Ell.ratio_error h hr
  have h1 := prod (Ell.mass true Ell.Yp_mem p) hv.1
  have h2 := prod (plus Body.B_right (Ell.J_size true Ell.Yp_mem)) hv.2
  rw [show (B (epX true)+j)*R-(B (epX true)+Ell.J true Yp)*(Yp/Z F)^m =
    (j-Ell.J true Yp)*R+(B (epX true)+Ell.J true Yp)*(R-(Yp/Z F)^m) by ring]
  exact (plus h1 h2).trans (by norm_num)

#print axioms base_error
#print axioms jump_error

end
end PeakEarly.Verify
