import Quartic75.Late.LLData

/-! # Contact geometry in the signed square-root coordinate -/
namespace LateChord
noncomputable section
open Quartic75 Dyadic
open Dyadic.ChordForm (wallU wallW)
variable {l s t : ℝ}

def endS (i : Bool) (l : ℝ) := if i then y true l else -y false l

theorem Q_der (t : ℝ) : HasDerivAt Q (Q' t) t := ChordForm.wall_Q_deriv t

theorem K_der (t : ℝ) : HasDerivAt K (K' t) t := by
  apply (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t)).congr_deriv
  unfold K' Contact.a Contact.b wallU wallW Aux.dK Aux.U Aux.W
  ring

theorem shape_pos (hs : |s| < 1) : 0 < 1-s^2 := by
  have hp := (sq_lt_sq₀ (abs_nonneg s) (show (0:ℝ) ≤ 1 by norm_num)).mpr hs
  rw [sq_abs,one_pow] at hp
  exact sub_pos.mpr hp

theorem J_anti (hs : |s| ≤ t) (ht : t < 1) : J t ≤ J s := by
  have h₀ : 0 ≤ t := (abs_nonneg _).trans hs
  have hp := shape_pos (s:=t) (by rwa [abs_of_nonneg h₀])
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h₂
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log hp (sub_le_sub_left h₂ _)) Chart.m_pos.le)

theorem J_le_one (hs : |s| < 1) : J s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le
    (Real.log_nonpos (shape_pos hs).le (sub_le_self _ (sq_nonneg _))))

theorem J_der (hs : |s| < 1) : HasDerivAt J (-2*Chart.m*s*J s/(1-s^2)) s := by
  have hd := (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id' s).pow 2)
  have he := ((hd.log (shape_pos hs).ne').const_mul Chart.m).exp
  apply he.congr_deriv
  simp only [J,Pi.sub_apply,Pi.pow_apply]
  ring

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

theorem y_size (ht : Good l) (i : Bool) : 2/1000 < y i l ∧ y i l < 32/100 := by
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
  have hx : x i l ≤ 321/1000 := by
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
end LateChord
