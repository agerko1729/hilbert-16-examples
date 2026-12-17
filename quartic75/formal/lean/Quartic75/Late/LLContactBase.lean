import Quartic75.Late.LLData
import Quartic75.Medium.MCWallDeriv

/-! # Height parameter and wall conics near the late contacts -/
namespace LateChord
noncomputable section
open Quartic75 Dyadic Set
set_option autoImplicit false
variable {t a b l : ℝ}
local notation "J" => Icc (-117/1000:ℝ) (321/1000)
local notation "q" => (Data.q:ℝ)

theorem r_der (l : ℝ) : HasDerivAt r (tau l / q) l :=
  ((Real.hasDerivAt_exp l).const_add (q-1)).div_const q

private theorem rpos (l : ℝ) : 0 < r l := by
  have hp := Chart.q_bounds.1
  have he := tau_pos l
  unfold r
  exact div_pos (by linarith) (by linarith)

theorem h_der (l : ℝ) : HasDerivAt h (-(tau l / q / r l + 1/Chart.m)) l :=
  (((r_der l).log (rpos l).ne').add ((hasDerivAt_id' l).div_const Chart.m)).const_sub Chart.T

theorem h_anti : StrictAnti h := by
  apply strictAnti_of_deriv_neg
  intro l
  rw [(h_der l).deriv,neg_lt_zero]
  have hq : 0 < q := by linarith only [Chart.q_bounds.1]
  have hm := Chart.m_pos
  have he := tau_pos l
  have hr := rpos l
  positivity

theorem Q_both (ht : t ∈ J) : 8/10 ≤ Q t ∧ Q t ≤ 1 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [ht.1,ht.2,Chart.d_bounds.1,Chart.d_bounds.2]

private lemma K_eq (t : ℝ) : K t = K 0 + 2*Contact.b*t-Contact.a*t^2 := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
  ring

theorem right_K (ht : t ∈ Icc (12/100:ℝ) (321/1000)) : 1/10 ≤ K t := by
  have hz : 1/10 < K 0 := Chart.wall_at_zero.2
  have hp : 0 ≤ t := by linarith only [ht.1]
  have hd : 0 ≤ 2*Contact.b-Contact.a*t := by
    linarith only [MidChord.Wall.b_bound.1,ht.2,
      mul_le_mul_of_nonneg_right MidChord.Wall.a_bound hp]
  rw [K_eq t]
  linarith only [hz,mul_nonneg hp hd]

theorem Q_dist (ha : a ∈ J) (hb : b ∈ J) : |Q a-Q b| ≤ |a-b| := by
  have he : Q a-Q b = (a-b)*(-a-b) := by simp only [Q,Contact.Q,Chart.Q_formula]; ring
  rw [he,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [ha.2,hb.2],by linarith only [ha.1,hb.1]⟩

theorem K_dist (ha : a ∈ J) (hb : b ∈ J) : |K a-K b| ≤ 10*|a-b| := by
  have he : K a-K b = (2*Contact.b-Contact.a*(a+b))*(a-b) := by rw [K_eq a,K_eq b]; ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_left (show -1 ≤ a+b by linarith only [ha.1,hb.1]) Contact.a_pos.le
  have hu := mul_le_mul_of_nonneg_left (show a+b ≤ 1 by linarith only [ha.2,hb.2]) Contact.a_pos.le
  exact abs_le.mpr ⟨by linarith only [hu,MidChord.Wall.a_bound,MidChord.Wall.b_bound.1],
    by linarith only [hl,MidChord.Wall.a_bound,MidChord.Wall.b_bound.2]⟩

theorem Good.x_mem (ht : Good l) (i : Bool) : x i l ∈ J := by
  cases i
  · exact ⟨ht.left.1.le,by linarith only [ht.left.2]⟩
  · exact ⟨by linarith only [ht.right.1],ht.right.2.le⟩

theorem Good.K_bounds (ht : Good l) (i : Bool) : 0 < K (x i l) ∧ K (x i l) ≤ 1 := by
  refine ⟨?_,Chart.K_upper _ _⟩
  cases i
  · exact ht.contacts.apos.2
  · exact ht.contacts.bpos.2

theorem Good.y_mem (ht : Good l) (i : Bool) : 2/1000 < y i l ∧ y i l < 32/100 := by
  cases i
  · exact ⟨ht.lower,ht.order.trans ht.upper⟩
  · exact ⟨ht.lower.trans ht.order,ht.upper⟩

end
end LateChord
