import Quartic75.Exterior.PKAnchorHeight

/-! # Local inverse estimates in a closed interval -/
namespace PKChord.Anchor
open Quartic75 Set Dyadic
open LateChord (Q' K')
open LateChord.Wall (bm ba qd kd qd2 kd2)
noncomputable section
set_option autoImplicit false
variable {s t B : ℝ}

def box (t B : ℝ) := Icc (t-B) (t+B)

theorem box_dist (ht : s ∈ box t B) : |t-s| ≤ B :=
  abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩

theorem box_mem (h : 0 ≤ B) (t : ℝ) : t ∈ box t B :=
  ⟨by linarith only [h], by linarith only [h]⟩

theorem bracket {f : ℝ → ℝ} {y m : ℝ} (h : 0 ≤ B) (he : |f t-y| ≤ m*B)
    (hf : ∀ z ∈ box t B, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ box t B, m ≤ deriv f z) :
    ∃ z ∈ box t B, f z = y := by
  have hm := box_mem h t
  have hh : t-B ≤ t+B := hm.1.trans hm.2
  have hc : ContinuousOn f (box t B) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hi : DifferentiableOn ℝ f (interior (box t B)) :=
    fun z hz => (hf z (interior_subset hz)).differentiableWithinAt
  have hv := (convex_Icc (t-B) (t+B)).mul_sub_le_image_sub_of_le_deriv
    hc hi (fun z hz => hd z (interior_subset hz))
  have hl := hv _ (left_mem_Icc.mpr hh) _ hm hm.1
  have hr := hv _ hm _ (right_mem_Icc.mpr hh) hm.2
  have hH : y ∈ Icc (f (t-B)) (f (t+B)) :=
    ⟨by linarith only [hl,(abs_le.mp he).2], by linarith only [hr,(abs_le.mp he).1]⟩
  exact intermediate_value_Icc hh hc hH

theorem bracket_down {f : ℝ → ℝ} {y m : ℝ} (h : 0 ≤ B) (he : |f t-y| ≤ m*B)
    (hf : ∀ z ∈ box t B, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ box t B, deriv f z ≤ -m) :
    ∃ z ∈ box t B, f z = y := by
  have hh : |(-f) t - (-y)| ≤ m*B := by rw [Pi.neg_apply,neg_sub_neg,abs_sub_comm]; exact he
  have hs (z : ℝ) (hz : z ∈ box t B) : m ≤ deriv (-f) z := by
    rw [((hf z hz).hasDerivAt.neg).deriv]
    linarith only [hd z hz]
  obtain ⟨z,hz,he⟩ := bracket h hh (fun z hz => (hf z hz).neg) hs
  exact ⟨z,hz,neg_inj.mp he⟩

def wallBox := Icc (-34/100:ℝ) 0

theorem Q_bounds (ht : t ∈ wallBox) : 8/10 ≤ Q t ∧ Q t ≤ 1 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [ht.1,ht.2,Chart.d_bounds.1,Chart.d_bounds.2]

theorem Q_dist (hs : s ∈ wallBox) (ht : t ∈ wallBox) : |Q s-Q t| ≤ |s-t| := by
  have he : Q s-Q t = (s-t)*(-s-t) := by simp only [Q,Contact.Q,Chart.Q_formula]; ring
  rw [he,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [hs.2,ht.2],by linarith only [hs.1,ht.1]⟩

private theorem ka : |Contact.a| ≤ 3 := by
  rw [abs_of_pos Contact.a_pos]
  linarith only [MidChord.Wall.a_bound]

private theorem kp (ht : t ∈ wallBox) : |K' t| ≤ 6 := by
  unfold K'
  have hb : |Contact.b| ≤ 3/2 :=
    abs_le.mpr ⟨by linarith only [MidChord.Wall.b_bound.1],by linarith only [MidChord.Wall.b_bound.2]⟩
  have hx : |t| ≤ 1/2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  exact (bm (show |(2:ℝ)| ≤ 2 by norm_num) (LateChord.Wall.bs hb (bm ka hx))).trans (by norm_num)

theorem K_dist (hs : s ∈ wallBox) (ht : t ∈ wallBox) : |K s-K t| ≤ 6*|s-t| := by
  have hh (z : ℝ) (hz : z ∈ wallBox) : ‖deriv K z‖ ≤ 6 := by
    change |deriv LateChord.K z| ≤ _
    rw [(kd z).deriv]
    exact kp hz
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (kd z).differentiableAt)
    hh (convex_Icc _ _) ht hs

private theorem dd (u : ℝ) : HasDerivAt den
    (Q' u*K' u+Q u*(-2*Contact.a) + Chart.m*(K' u*Q' u+K u*(-2))) u := by
  apply (((qd u).mul (kd2 u)).add (((kd u).const_mul Chart.m).mul (qd2 u))).congr_deriv
  change Q' u*K' u+Q u*(-2*Contact.a)+(Chart.m*K' u*Q' u+Chart.m*K u*(-2)) = _
  ring

theorem den_dist (hs : s ∈ wallBox) (ht : t ∈ wallBox) : |den s-den t| ≤ 10^5*|s-t| := by
  have hh (u : ℝ) (hu : u ∈ wallBox) : ‖deriv den u‖ ≤ 10^5 := by
    have hq : |Q u| ≤ 1 := abs_le.mpr ⟨by linarith only [(Q_bounds hu).1],(Q_bounds hu).2⟩
    have hd := K_dist hu (by norm_num [wallBox] : (0:ℝ) ∈ wallBox)
    rw [sub_zero,abs_of_nonpos hu.2] at hd
    have h0 : 1/10 < K 0 := Chart.wall_at_zero.2
    have hk : |K u| ≤ 4 :=
      abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1,hu.1,h0], (Chart.K_upper _ _).trans (by norm_num)⟩
    have hQ : |Q' u| ≤ 1 := by unfold Q'; rw [abs_le]; constructor <;> linarith only [hu.1,hu.2]
    have hK := kp hu
    have hb : |(-2:ℝ)| ≤ 2 := by norm_num
    have hm : |Chart.m| ≤ 736 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
    rw [Real.norm_eq_abs,(dd u).deriv]
    exact (ba (ba (bm hQ hK) (bm hq (bm hb ka)))
      (bm hm (ba (bm hK hQ) (bm hk hb)))).trans (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (dd u).differentiableAt)
    hh (convex_Icc _ _) ht hs

end
end PKChord.Anchor
