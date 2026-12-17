import Quartic75.Deep.DPData
import Quartic75.Late.LLContact
import Quartic75.Center.WCWallBase

/-! # Height parameter and wall conics near the deep contacts -/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic Set
set_option autoImplicit false
variable {t a b l : ℝ}
local notation "J" => Icc (-117/1000:ℝ) (541/1000)

export LateChord (r_der h_der h_anti)

theorem Q_both (ht : t ∈ J) : 6/10 ≤ Q t ∧ Q t ≤ 1 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [ht.1,ht.2,Chart.d_bounds.1,Chart.d_bounds.2]

private lemma K_eq (t : ℝ) : K t = K 0 + 2*Contact.b*t-Contact.a*t^2 := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
  ring

theorem right_K (ht : t ∈ Icc (537/1000:ℝ) (541/1000)) : 1/10 ≤ K t := by
  have hz : 1/10 < K 0 := Chart.wall_at_zero.2
  have hp : 0 ≤ t := by linarith only [ht.1]
  have hd : 0 ≤ 2*Contact.b-Contact.a*t := by
    linarith only [WideChord.Wall.b_range.1,ht.2,
      mul_le_mul_of_nonneg_right MidChord.Wall.a_bound hp]
  rw [K_eq t]
  linarith only [hz,mul_nonneg hp hd]

theorem Q_dist (ha : a ∈ J) (hb : b ∈ J) : |Q a-Q b| ≤ 2*|a-b| := by
  have he : Q a-Q b = (a-b)*(-a-b) := by simp only [Q,Contact.Q,Chart.Q_formula]; ring
  rw [he,abs_mul,_root_.mul_comm |a-b|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [ha.2,hb.2],by linarith only [ha.1,hb.1]⟩

theorem K_dist (ha : a ∈ J) (hb : b ∈ J) : |K a-K b| ≤ 10*|a-b| := by
  have he : K a-K b = (2*Contact.b-Contact.a*(a+b))*(a-b) := by rw [K_eq a,K_eq b]; ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_left (show -1 ≤ a+b by linarith only [ha.1,hb.1]) Contact.a_pos.le
  have hu := mul_le_mul_of_nonneg_left (show a+b ≤ 2 by linarith only [ha.2,hb.2]) Contact.a_pos.le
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

theorem Good.y_mem (ht : Good l) (i : Bool) : 2/1000 < y i l ∧ y i l < 55/100 := by
  cases i
  · exact ⟨ht.lower,ht.order.trans ht.upper⟩
  · exact ⟨ht.lower.trans ht.order,ht.upper⟩

end
end DeepChord
