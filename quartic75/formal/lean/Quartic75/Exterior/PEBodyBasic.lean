import Quartic75.Exterior.PEMassBase
import Quartic75.Exterior.PKArcJet

/-! # Bounds on both axes from the ellipse to the lower peak -/
namespace PeakEarly.Body
open Quartic75 Set
noncomputable section
set_option autoImplicit false
variable {F z v : ℝ}

def rad (F z : ℝ) := (q*(1-z)-1-kAt F z)/delta

theorem idelta : |delta⁻¹| ≤ 1/10 := by
  rw [abs_of_pos (inv_pos.mpr Dyadic.ChordForm.delta_pos),← one_div]
  exact one_div_le_one_div_of_le (by norm_num) PKChord.delta_range.1.le

theorem k_anti (F : ℝ) (hz : 0 < z) (hv : z ≤ v) : kAt F v ≤ kAt F z :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hz hv) F) Chart.m_pos.le)

theorem k_lower (h : Good F) (hp : 0 < z) (hz : z ≤ Z F) : 1 ≤ kAt F z := by
  have he := k_anti F hp hz
  rw [h.kAt_Z] at he
  exact (Locate.kl ⟨h.left.1.le,h.left.2.le⟩).1.le.trans he

theorem k_upper (h : Good F) (hz : a F ≤ z) : kAt F z ≤ 13 := by
  have he := k_anti F h.turns.pos hz
  rw [← h.turns.lo] at he
  linarith only [he,Peak75.q_bounds.2,mul_pos Peak75.Coords.q_pos h.turns.pos]

theorem L_range : 2/100 ≤ L ∧ L ≤ 1/10 := by
  have hp := Peak75.Coords.p_pos
  have h : (1:ℝ)/p ≤ 98/100 := (div_le_iff₀ hp).mpr (by linarith only [Peak75.p_bounds.1])
  have h' : (9:ℝ)/10 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith only [Peak75.p_bounds.2])
  change _ ≤ 1-1/p ∧ 1-1/p ≤ _
  constructor <;> linarith only [h,h']

theorem u_le_e (F z : ℝ) : uAbs F z ≤ ue z :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_self _ (Peak75.Nominal.kAt_pos ..).le)
    Dyadic.ChordForm.delta_pos.le)

theorem w_le_a (F z : ℝ) : we z ≤ wAbs F z :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Peak75.Nominal.kAt_pos ..).le)
    Dyadic.ChordForm.delta_pos.le)

theorem ue_upper (hz : 0 ≤ z) : ue z ≤ 2 := by
  apply (Real.sqrt_le_sqrt (y:=4) ?_).trans (by norm_num)
  apply (div_le_iff₀ Dyadic.ChordForm.delta_pos).mpr
  linarith only [PKChord.delta_range.1,Peak75.q_bounds.2,mul_nonneg Peak75.Coords.q_pos.le hz]

theorem we_upper (hz : z ≤ 1) : we z ≤ 2 := by
  apply (Real.sqrt_le_sqrt (y:=4) ?_).trans (by norm_num)
  apply (div_le_iff₀ Dyadic.ChordForm.delta_pos).mpr
  linarith only [PKChord.delta_range.1,mul_le_mul_of_nonneg_left hz Peak75.Coords.p_pos.le]

theorem wAbs_upper (h : Good F) (hl : a F ≤ z) (hr : z ≤ 1) : wAbs F z ≤ 2 := by
  apply (Real.sqrt_le_sqrt (y:=4) ?_).trans (by norm_num)
  apply (div_le_iff₀ Dyadic.ChordForm.delta_pos).mpr
  linarith only [PKChord.delta_range.1,mul_le_mul_of_nonneg_left hr Peak75.Coords.p_pos.le,k_upper h hl]

theorem we_lower (hz : 1/10 ≤ z) : 1/100 ≤ we z := by
  have h : (1/100:ℝ)^2 ≤ (1-p+p*z)/delta := (le_div_iff₀ Dyadic.ChordForm.delta_pos).mpr
    (by linarith only [Peak75.p_bounds.2,PKChord.delta_range.2,mul_le_mul_of_nonneg_left hz Peak75.Coords.p_pos.le])
  exact (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt h)

theorem ym_rad (h : Good F) : (1/100:ℝ)^2 ≤ rad F Ym := by
  have hk := k_anti F h.Y_pos h.yr_gt.le
  rw [h.kAt_Y] at hk
  have hh : -K (r F) ≤ 6/10^85 := (Locate.kr ⟨h.right.1.le,h.right.2.le⟩).2
  apply (le_div_iff₀ Dyadic.ChordForm.delta_pos).mpr
  have hv := mul_le_mul_of_nonneg_left Ym_bounds.2.le Peak75.Coords.q_pos.le
  linarith only [hk,hh,hv,PKChord.delta_range.2,Peak75.q_sharp.1]

end
end PeakEarly.Body
