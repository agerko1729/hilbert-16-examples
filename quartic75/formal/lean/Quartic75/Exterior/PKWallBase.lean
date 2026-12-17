import Quartic75.Exterior.PKGeomBase
import Quartic75.Late.LLWallMarker

/-! # The part of the exterior wall between the contacts -/
namespace PKChord
open Quartic75 Dyadic Set
open LateChord (Q' K' Q_der K_der)
noncomputable section
set_option autoImplicit false

abbrev band := Icc (-35/100:ℝ) (-11/100)
variable {s l v w : ℝ}

theorem Q_both (hs : s ∈ band) : 8/10 ≤ Q s ∧ Q s ≤ 1 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [hs.1,hs.2,Chart.d_bounds.1,Chart.d_bounds.2]

theorem Qp (hs : s ∈ band) : 0 < Q s := lt_of_lt_of_le (by norm_num) (Q_both hs).1
theorem qsmall (hs : s ∈ band) : |Q' s| ≤ 1 := by
  unfold Q'
  exact abs_le.mpr ⟨by linarith only [hs.2],by linarith only [hs.1]⟩

theorem kslope (hs : s ∈ band) : 0 < K' s ∧ K' s ≤ 5 := by
  unfold K'
  have hl := mul_le_mul_of_nonneg_left hs.1 Contact.a_pos.le
  have hu := mul_le_mul_of_nonneg_left hs.2 Contact.a_pos.le
  exact ⟨by linarith only [hu,Contact.a_pos,MidChord.Wall.b_bound.1],
    by linarith only [hl,MidChord.Wall.a_bound,MidChord.Wall.b_bound.2]⟩

theorem ksmall (hs : s ∈ band) : |K' s| ≤ 5 := by
  rw [abs_of_pos (kslope hs).1]
  exact (kslope hs).2

theorem K_mono : MonotoneOn K band := by
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (K_der x).continuousAt.continuousWithinAt) ?_).monotoneOn
  intro x hx
  rw [(K_der x).deriv]
  exact (kslope (interior_subset hx)).1

theorem K_size (hs : s ∈ band) : |K s| ≤ 2 := by
  have h := K_mono (by norm_num : (-35/100:ℝ) ∈ band) hs hs.1
  have he : K (-35/100) = K 0 - 2*Contact.b*(35/100) - Contact.a*(35/100)^2 := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
    ring
  rw [he] at h
  have h0 : 0 < K 0 := lt_trans (by norm_num) Chart.wall_at_zero.2
  exact abs_le.mpr ⟨by linarith only [h,h0,MidChord.Wall.a_bound,MidChord.Wall.b_bound.2],
    (Chart.K_upper _ _).trans (by norm_num)⟩

theorem Good.x_mem (ht : Good l) (i : Bool) : x i l ∈ band := by
  cases i
  · exact ⟨by linarith only [ht.left.1],by linarith only [ht.left.2]⟩
  · exact ⟨by linarith only [ht.right.1],by linarith only [ht.right.2]⟩

def Safe (l s : ℝ) := s ∈ band ∧ tau l/2 ≤ -K s

theorem Safe.seg (hv : Safe l v) (hw : Safe l w) (hs : s ∈ Icc v w) : Safe l s := by
  have hm : s ∈ band := ⟨hv.1.1.trans hs.1,hs.2.trans hw.1.2⟩
  exact ⟨hm,hw.2.trans (neg_le_neg (K_mono hm hw.1 hs.2))⟩

theorem Safe.useg (hv : Safe l v) (hw : Safe l w) (hs : s ∈ uIcc v w) : Safe l s := by
  rcases le_total v w with hl|hr
  · exact hv.seg hw (uIcc_of_le hl ▸ hs)
  · exact hw.seg hv (uIcc_of_ge hr ▸ hs)

theorem Safe.kn (ht : Safe l s) : K s < 0 := neg_pos.mp (lt_of_lt_of_le (half_pos (tau_pos _)) ht.2)

theorem Good.endpoint_safe (ht : Good l) (i : Bool) : Safe l (x i l) := by
  refine ⟨ht.x_mem i,?_⟩
  rw [← ht.k_end i]
  exact (half_le_self (tau_pos _).le).trans (ht.k_mem (ht.y_mem i)).1

theorem Good.wall_safe (ht : Good l) (hs : s ∈ uIcc (x false l) (x true l)) : Safe l s :=
  (ht.endpoint_safe false).useg (ht.endpoint_safe true) hs

end
end PKChord
