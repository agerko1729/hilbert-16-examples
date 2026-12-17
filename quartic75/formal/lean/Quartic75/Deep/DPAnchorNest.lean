import Quartic75.Deep.DPAnchorRoot

/-!
# Intermediate contacts of nested chords

At the deepest endpoint the full chord lies in the positive
conics. Its wall segment therefore supplies a continuous path
between the two exact contact heights on each side separately.
-/
namespace DeepChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

variable {l t u : ℝ}

theorem Good.between (P : Good l) (R : Good u) (ht : t ∈ Icc l u) :
    Center75.Nominal.Contacts (h t) (x false t) (x true t) ∧
    x false t ∈ Icc (x false l) (x false u) ∧
    x true t ∈ Icc (x true u) (x true l) := by
  let F := Dyadic.Contact.height
  have hl : Chart.T - h l ≤ Chart.T - h t := sub_le_sub_left (h_anti.antitone ht.1) _
  have hr : Chart.T - h t ≤ Chart.T - h u := sub_le_sub_left (h_anti.antitone ht.2) _
  have hL := P.contacts.inside R.contacts.apos ((hl.trans hr).trans_eq R.contacts.left.symm)
  have hR := P.contacts.inside R.contacts.bpos ((hl.trans hr).trans_eq R.contacts.right.symm)
  have hc : ContinuousOn F (Icc (x false l) (x true l)) := by
    intro s hs
    obtain ⟨hq,hk⟩ := P.contacts.pos hs
    exact (wall_der hq hk).continuousAt.continuousWithinAt
  have hv : Chart.T-h t ∈ Icc (F (x false l)) (F (x false u)) :=
    ⟨P.contacts.left.le.trans hl, hr.trans R.contacts.left.ge⟩
  have hw : Chart.T-h t ∈ Icc (F (x true l)) (F (x true u)) :=
    ⟨P.contacts.right.le.trans hl, hr.trans R.contacts.right.ge⟩
  obtain ⟨c,hc₀,hc'⟩ := intermediate_value_Icc hL.1 (hc.mono (Icc_subset_Icc le_rfl hL.2)) hv
  obtain ⟨d,hd₀,hd'⟩ := intermediate_value_Icc' hR.2 (hc.mono (Icc_subset_Icc hR.1 le_rfl)) hw
  have q : Center75.Nominal.Contacts (h t) c d := {
    a_lt := lt_of_le_of_lt hc₀.2 R.contacts.a_lt
    b_gt := lt_of_lt_of_le R.contacts.b_gt hd₀.1
    apos := P.contacts.pos ⟨hc₀.1, hc₀.2.trans hL.2⟩
    bpos := P.contacts.pos ⟨hR.1.trans hd₀.1, hd₀.2⟩
    left := hc'
    right := hd' }
  have ha : x false t = c := congrArg Prod.fst q.endpoints
  have hb : x true t = d := congrArg Prod.snd q.endpoints
  rw [ha,hb]
  exact ⟨q,hc₀,hd₀⟩

theorem r_mono : Monotone r := by
  intro l u hlu
  unfold r
  apply div_le_div_of_nonneg_right _ (by linarith only [Chart.q_bounds.1])
  have ht : tau l ≤ tau u := Real.exp_le_exp.mpr hlu
  linarith only [ht]

theorem Good.r_diff (P : Good l) (R : Good u) : r u - r l ≤ 1/10^7 := by
  rw [show r u - r l = (tau u - tau l) / (Data.q:ℝ) by unfold r; ring,
    div_le_iff₀ (by linarith only [Chart.q_bounds.1])]
  linarith only [P.small.1, R.small.2, Chart.q_bounds.1]

theorem Q_left_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) : Q a ≤ Q b := by
  have hh := pow_le_pow_left₀ (neg_nonneg.mpr hb) (neg_le_neg hab) 2
  simp only [Q, Dyadic.Contact.Q, Chart.Q_formula]
  linarith only [hh]

theorem Q_right_anti {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) : Q b ≤ Q a := by
  have hh := pow_le_pow_left₀ ha hab 2
  simp only [Q, Dyadic.Contact.Q, Chart.Q_formula]
  linarith only [hh]

#print axioms Good.between

end
end DeepChord
