import Quartic75.Exterior.PEContactBase

/-! # Existence of all four contacts on the two earlier peak windows -/
namespace PeakEarly
noncomputable section
open Quartic75 Dyadic Set
open PKChord.Move (gap)
open Peak75.Nominal (kAt_pos)
set_option autoImplicit false
variable {F s : ℝ}
local notation "m" => Chart.m

namespace Locate

private theorem crossing {f : ℝ → ℝ} {lo hi : ℝ}
    (hl : lo ≤ hi) (hc : ContinuousOn f (Icc lo hi))
    (he : f lo < 0 ∧ 0 < f hi ∨ 0 < f lo ∧ f hi < 0) :
    ∃ u ∈ Ioo lo hi, f u = 0 := by
  obtain ⟨u,hu,he'⟩ : ∃ u ∈ Icc lo hi, f u = 0 := by
    rcases he with h | h
    · exact intermediate_value_Icc hl hc ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' hl hc ⟨h.2.le,h.1.le⟩
  have h₁ : lo ≠ u := by rintro rfl; rw [he'] at he; rcases he with h|h <;> exact lt_irrefl _ h.1
  have h₂ : u ≠ hi := by rintro rfl; rw [he'] at he; rcases he with h|h <;> exact lt_irrefl _ h.2
  exact ⟨u,⟨hu.1.lt_of_ne h₁,hu.2.lt_of_ne h₂⟩,he'⟩

private def contact (F s : ℝ) := -K s-kAt F (Q s)
private def turn (F s : ℝ) := gap s-kAt F s

private theorem level_c (hz : 0 < s) : ContinuousAt (kAt F) s :=
  (continuousAt_const.mul (continuousAt_const.sub (Real.continuousAt_log hz.ne'))).rexp

private theorem contact_c {J : Set ℝ} (hh : ∀ s ∈ J, 0 < Q s) : ContinuousOn (contact F) J := by
  intro s hs
  have hd := (level_c (F:=F) (hh s hs)).comp (LateChord.Wall.qd s).continuousAt
  exact ((LateChord.Wall.kd s).continuousAt.neg.sub hd).continuousWithinAt

private theorem turn_c {u v : ℝ} (hh : 0 < u) : ContinuousOn (turn F) (Icc u v) := fun s hs =>
  ((PKChord.Move.gap_der s).continuousAt.sub (level_c (hh.trans_le hs.1))).continuousWithinAt

private theorem find_left (hf : Window F) :
    ∃ s ∈ Ioo (-91/100:ℝ) (-5/10), -K s = kAt F (Q s) ∧ 11/100 < Q s ∧ Q s < 66/100 := by
  have h1 : (-91/100:ℝ) ∈ left := by norm_num [left]
  have h2 : (-53/100:ℝ) ∈ left := by norm_num [left]
  have h3 : Q (-91/100) < 11/100 := by
    rw [LowChord.Q_eq]
    change 1-d^2-(-91/100)^2 < 11/100
    nlinarith only [Peak75.d_bounds.1]
  have h4 : 65/100 ≤ Q (-53/100) := by
    rw [LowChord.Q_eq]
    change 65/100 ≤ 1-d^2-(-53/100)^2
    nlinarith only [Peak75.d_bounds.1,Peak75.d_bounds.2]
  have hc : ContinuousOn (contact F) (Icc (-91/100:ℝ) (-53/100)) :=
    contact_c (fun s hs => lt_trans (by norm_num) (ql ⟨hs.1,hs.2.trans h2.2⟩).1)
  have hl : contact F (-91/100) < 0 := by
    have ht := large hf (lt_trans (by norm_num) (ql h1).1) h3.le
    unfold contact
    linarith only [ht,(kl h1).2]
  have hr : 0 < contact F (-53/100) := by
    have hx := Real.log_le_log (Real.exp_pos _) (hf.2.trans h4)
    rw [Real.log_exp] at hx
    have he : kAt F (Q (-53/100)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le (sub_nonpos.mpr hx))
    exact sub_pos.mpr (he.trans_lt (kl h2).1)
  obtain ⟨s,hs,he⟩ := crossing (by norm_num) hc (Or.inl ⟨hl,hr⟩)
  have hz : s ∈ left := ⟨hs.1.le,hs.2.le.trans h2.2⟩
  have he' : -K s = kAt F (Q s) := sub_eq_zero.mp he
  refine ⟨s,⟨hs.1,hs.2.trans_le h2.2⟩,he',?_,?_⟩
  · by_contra! hn
    linarith only [large hf (lt_trans (by norm_num) (ql hz).1) hn,he',(kl hz).2]
  · rw [LowChord.Q_eq]
    change 1-d^2-s^2 < 66/100
    nlinarith only [hs.2,Peak75.d_bounds.1]

private theorem find_right (hf : Window F) :
    ∃ s ∈ Ioo (epX false-1/10^85) (epX false), -K s = kAt F (Q s) := by
  have ha : epX false-1/10^85 ≤ epX false := sub_le_self _ (by positivity)
  have hb : epX false-1/10^85 ∈ right := ⟨le_rfl,ha⟩
  have hc : ContinuousOn (contact F) right := contact_c (fun _ hs => lt_trans (by norm_num) (qr hs).1)
  have hl : 0 < contact F (epX false-1/10^85) := by
    unfold contact
    linarith only [small hf (qr hb).1.le,(kr hb).1]
  have hr : contact F (epX false) < 0 := by
    unfold contact
    rw [show K (epX false) = 0 from EllipseRef.epX_K false,neg_zero]
    exact sub_neg.mpr (kAt_pos _ _)
  obtain ⟨s,hs,he⟩ := crossing ha hc (Or.inr ⟨hl,hr⟩)
  exact ⟨s,hs,sub_eq_zero.mp he⟩

private theorem find_lower (hf : Window F) (hs : s ∈ left) (he : -K s = kAt F (Q s))
    (hz : 11/100 < Q s) : ∃ u ∈ Ioo (11/100:ℝ) (Q s), gap u = kAt F u := by
  have hl : turn F (11/100) < 0 := by
    change q*(1-11/100)-1-kAt F (11/100) < 0
    linarith only [Peak75.q_bounds.2,large hf (show (0:ℝ)<11/100 by norm_num) le_rfl]
  have hr : 0 < turn F (Q s) := by
    rw [turn,← he,sub_neg_eq_add]
    exact interior hs
  obtain ⟨u,hu,h⟩ := crossing hz.le (turn_c (by norm_num)) (Or.inl ⟨hl,hr⟩)
  exact ⟨u,hu,sub_eq_zero.mp h⟩

private theorem find_upper (hf : Window F) :
    ∃ v ∈ Ioo (A-1/10^100) A, gap v = kAt F v := by
  have hp := crest.1
  have hl : 0 < turn F (A-1/10^100) := by
    rw [turn,gap_eq]
    linarith only [small hf (show 919/1000 ≤ A-1/10^100 by linarith only [hp]),Peak75.q_bounds.1]
  have hr : turn F A < 0 := by rw [turn,gap_eq,sub_self,mul_zero]; exact sub_neg.mpr (kAt_pos _ _)
  obtain ⟨v,hv,h⟩ := crossing (sub_le_self _ (by positivity))
    (turn_c (lt_trans (by norm_num) hp)) (Or.inr ⟨hl,hr⟩)
  exact ⟨v,hv,sub_eq_zero.mp h⟩

end Locate

theorem Window.good (hf : Window F) : Good F := by
  obtain ⟨s,hs,h1,h2,h3⟩ := Locate.find_left hf
  obtain ⟨t,ht,h4⟩ := Locate.find_right hf
  have h5 := Locate.qr (Ioo_subset_Icc_self ht)
  have hc : Contacts F s t := ⟨by linarith only [hs.2,ht.1,LowChord.ep_left.1],
    by linarith only [ht.2,LowChord.ep_left.2],
    ⟨lt_trans (by norm_num) h2,neg_pos.mp (h1.symm ▸ kAt_pos F (Q s))⟩,
    ⟨lt_trans (by norm_num) h5.1,neg_pos.mp (h4.symm ▸ kAt_pos F (Q t))⟩,
    Locate.height h1,Locate.height h4⟩
  obtain ⟨u,hu,h6⟩ := Locate.find_lower hf (Ioo_subset_Icc_self hs) h1 h2
  obtain ⟨v,hv,h7⟩ := Locate.find_upper hf
  have h8 := h5.2.trans (Locate.crest.1.trans hv.1)
  have hh : Turns F u v := ⟨lt_trans (by norm_num) hu.1,by linarith only [hu.2,h3,h5.1,h8],h6,h7⟩
  have h9 : l F = s := congrArg Prod.fst hc.eq
  have h10 : r F = t := congrArg Prod.snd hc.eq
  have h11 : a F = u := congrArg Prod.fst hh.eq
  have h12 : b F = v := congrArg Prod.snd hh.eq
  subst s
  subst t
  subst u
  subst v
  exact ⟨hh,hc,hu.1,hu.2,h3,h5.1,h8,hs,ht,hv⟩

#print axioms Window.good
end
end PeakEarly
