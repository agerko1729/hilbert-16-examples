import Quartic75.Late.LLGeometry
import Quartic75.Deep.DPData

/-! # Contact geometry in the signed square-root coordinate -/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic
open Dyadic.ChordForm (wallU wallW)
variable {l s t : ℝ}

export LateChord (endS Q_der K_der shape_pos J_anti J_le_one J_der)

namespace Good

theorem x_pos (ht : Good l) (i : Bool) : 0 < Q (x i l) ∧ 0 < K (x i l) := by
  cases i
  · exact ht.contacts.apos
  · exact ht.contacts.bpos

theorem x_height (ht : Good l) (i : Bool) :
    Contact.height (x i l) = Real.log (r l) + l/Chart.m := by
  rw [show Real.log (r l)+l/Chart.m = Chart.T-h l by unfold h; ring]
  cases i
  · exact ht.contacts.left
  · exact ht.contacts.right

theorem y_size (ht : Good l) (i : Bool) : 2/1000 < y i l ∧ y i l < 55/100 := by
  cases i
  · exact ⟨ht.lower,ht.order.trans ht.upper⟩
  · exact ⟨ht.lower.trans ht.order,ht.upper⟩

theorem z_end (ht : Good l) (i : Bool) : z l (y i l) = Q (x i l) := by
  have hp : 0 < y i l := lt_trans (by norm_num) (ht.y_size i).1
  have hh := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  have hr : r l ≠ 0 := (lt_trans (by norm_num) ht.turn.1).ne'
  unfold z y
  rw [hh,sub_sub_cancel,mul_div_cancel₀ _ hr]

theorem k_end (ht : Good l) (i : Bool) : k l (y i l) = K (x i l) := by
  have he := ht.x_height i
  have hr : r l ≠ 0 := (lt_trans (by norm_num) ht.turn.1).ne'
  have hc := ht.x_pos i
  have hy := ht.y_size i
  have hz := shape_pos (s:=y i l) (abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  change Real.log (Q (x i l)) + Real.log (K (x i l))/Chart.m = _ at he
  rw [← ht.z_end i,z,Real.log_mul hr hz.ne'] at he
  have hv : l-Chart.m*Real.log (1-(y i l)^2) = Real.log (K (x i l)) := by
    field_simp [Chart.m_pos.ne'] at he
    linarith only [he]
  rw [k,tau,J,← Real.exp_sub,hv,Real.exp_log hc.2]

theorem inside (ht : Good l) (hs : |s| ≤ y true l) : Inside l s := by
  refine ⟨ht.turn,ht.scale,hs.trans_lt ht.upper,?_⟩
  have he : k l s ≤ k l (y true l) := div_le_div_of_nonneg_left (tau_pos l).le
    (J_pos _) (J_anti hs (ht.upper.trans (by norm_num)))
  rw [ht.k_end] at he
  exact he.trans_lt (ht.rightK.2.trans (by norm_num))

theorem wallU_L (ht : Good l) : wallU (x false l) < 0 := by
  obtain ⟨hc,_,_,he⟩ := Chart.rotation_bounds
  have ha := mul_le_mul_of_nonpos_right hc.le
    (show x false l ≤ 0 by linarith only [ht.left.2])
  have hd := mul_le_mul_of_nonneg_right he.le
    (show (0:ℝ) ≤ Data.d by linarith only [Chart.d_bounds.1])
  unfold wallU Aux.U
  linarith only [ha,hd,ht.left.2,Chart.d_bounds.2]

theorem wallU_R (ht : Good l) : 0 < wallU (x true l) := by
  have hc : (0:ℝ) < Data.c := by linarith only [Chart.rotation_bounds.1]
  have he : (0:ℝ) < Data.e := by linarith only [Chart.rotation_bounds.2.2.1]
  have hd : (0:ℝ) < Data.d := by linarith only [Chart.d_bounds.1]
  have hx : 0 < x true l := by linarith only [ht.right.1]
  unfold wallU Aux.U
  linarith only [mul_pos hc hx,mul_pos he hd]

theorem wallW_neg (ht : Good l) (i : Bool) : wallW (x i l) < 0 := by
  obtain ⟨hc,_,he,he'⟩ := Chart.rotation_bounds
  have hx : x i l ≤ 541/1000 := by
    cases i
    · linarith only [ht.left.2]
    · exact ht.right.2.le
  have ha := mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ Data.e by linarith only [he])
  have hd := mul_le_mul_of_nonneg_right hc.le
    (show (0:ℝ) ≤ Data.d by linarith only [Chart.d_bounds.1])
  unfold wallW Aux.W
  linarith only [ha,hd,he',Chart.d_bounds.1]
end Good
end
end DeepChord
