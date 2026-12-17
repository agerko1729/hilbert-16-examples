import Quartic77.Macro.Location
import Quartic77.Macro.Calibration
import Quartic77.Flow.CCNominal

/-! # The shallow contacts and the exponentially small reference term -/
namespace Low77
open Quartic77.Fixed
noncomputable section
variable {F : ℝ}

theorem exp_five : 140 ≤ Real.exp 5 := by
  have h₁ : (27/10:ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h := pow_le_pow_left₀ (by norm_num) h₁ 5
  rw [← Real.exp_nat_mul] at h
  norm_num only [Nat.cast_ofNat,mul_one] at h
  linarith only [h]

theorem tiny_of_low (hf : F ≤ -5) : Real.exp F ≤ 1/100 := by
  refine (Real.exp_le_exp.mpr hf).trans ?_
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [exp_five]

theorem low_of (hl : -31 < F) (hu : Real.exp F ≤ 485/10000) : Low F := by
  have range : 2/10^37 < Chart.T - F ∧ Chart.T - F < 32 := by
    constructor
    · linarith only [hu,Real.add_one_le_exp F,Center77.Shape.T_floor]
    · linarith only [hl,Chart.T_ceiling]
  have hc : Center77.Nominal.Contacts (Chart.T-F) (x false F) (x true F) :=
    Center77.Nominal.contacts ⟨by linarith only [range.1], by linarith only [range.2]⟩
  have hm := abs_le.mp (location hu hc false)
  have hp := abs_le.mp (location hu hc true)
  exact ⟨⟨hc,by linarith only [hm.2,ep_left.2],by linarith only [hp.1,ep_right.1],range⟩,hl,hu⟩

theorem Low.loc' (hf : Low F) (j : Bool) : |x j F-epX j| ≤ 1/10^12 :=
  (hf.loc j).trans (by norm_num)

theorem log_reference (F : ℝ) :
    -ref F = Real.exp (2788*Real.log EllipseRef77.A-30000*Real.log 10-2789*F) := by
  have hp := EllipseRef77.A_pos
  have h : Real.exp (30000*Real.log 10) = (10:ℝ)^(30000:ℕ) := by
    rw [show (30000:ℝ)=(30000:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [ref,weight,EllipseRef77.reference_value,Real.rpow_def_of_pos hp,Chart.m_eq,
    show (2789:ℝ)-1=2788 by norm_num,Real.exp_sub,Real.exp_sub,h,mul_comm (Real.log _)]
  simp only [mul_neg,div_eq_mul_inv,neg_mul,neg_neg,one_mul]

private theorem log_A : -1 ≤ Real.log EllipseRef77.A ∧ Real.log EllipseRef77.A ≤ 0 := by
  have hq : 2 ≤ (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
  have ha : 1/2 ≤ EllipseRef77.A := by
    unfold EllipseRef77.A
    linarith only [one_div_le_one_div_of_le (by norm_num) hq]
  have hb : EllipseRef77.A ≤ 1 := by
    unfold EllipseRef77.A
    have hp : 0 ≤ 1/(Data.q:ℝ) := by positivity
    linarith only [hp]
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1/2 by norm_num)
  exact ⟨by linarith only [h,Real.log_le_log (by norm_num) ha],
    Real.log_nonpos EllipseRef77.A_pos.le hb⟩

private theorem log_ten : 1 ≤ Real.log 10 ∧ Real.log 10 ≤ 5/2 := by
  have h₁ : Real.exp 1 ≤ 10 := by linarith only [Real.exp_one_lt_three]
  have h₂ : (10:ℝ)^2 ≤ Real.exp 5 := by linarith only [exp_five]
  have h₃ := Real.log_le_log (by norm_num) h₂
  rw [Real.log_pow,Real.log_exp] at h₃
  push_cast at h₃
  exact ⟨(Real.le_log_iff_exp_le (by norm_num)).mpr h₁, by linarith only [h₃]⟩

theorem ref_neg (F : ℝ) : ref F < 0 := by
  rw [← neg_pos,log_reference]
  exact Real.exp_pos _

theorem ref_small (hF : -10 ≤ F) : -1 ≤ ref F := by
  have h : -ref F ≤ 1 := by
    rw [log_reference,Real.exp_le_one_iff]
    linarith only [hF,log_A.2,log_ten.1]
  linarith only [h]

theorem ref_large : ref (-30) < -6000000 := by
  have h : Real.exp (2500+2500) ≤ -ref (-30) := by
    rw [log_reference,Real.exp_le_exp]
    linarith only [log_A.1,log_ten.2]
  rw [Real.exp_add] at h
  have h₁ := Real.add_one_le_exp 2500
  nlinarith only [h,h₁]

end
end Low77
