import Quartic75.Exterior.ARContactSign
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Uniqueness and local inversion of the four wall branches -/
namespace RingChord
open Quartic75 Dyadic Set Filter
open scoped Topology
open LowChord (epX Q' K' Q_eq K_eq ep_right qd kd)
open WideChord.Wall (a_range b_range)
noncomputable section
set_option autoImplicit false
variable {b j : Bool} {F s t : ℝ}

private lemma kd_eq (s t : ℝ) :
    K t-K s = (t-s)*(2*Contact.b-Contact.a*(t+s)) := by rw [K_eq s,K_eq t]; ring

private lemma rising (h : s ≤ t) (ht : t ≤ 0) : Q s ≤ Q t ∧ K s ≤ K t := by
  have he : 0 ≤ 2*Contact.b-Contact.a*(t+s) := by
    linarith only [b_range.1,mul_nonpos_of_nonneg_of_nonpos Contact.a_pos.le
      (show t+s ≤ 0 by linarith only [h,ht])]
  constructor
  · rw [Q_eq,Q_eq]; nlinarith only [h,ht]
  · rw [← sub_nonneg,kd_eq]
    exact mul_nonneg (sub_nonneg.mpr h) he

private lemma falling (h : s ≤ t) (hs : epX true ≤ s) : Q t ≤ Q s ∧ K t ≤ K s := by
  have hn : 0 ≤ s := by linarith only [hs,ep_right.1]
  have he : 2*Contact.b-Contact.a*(t+s) ≤ 0 := by
    linarith only [b_range.2,a_range.1,mul_le_mul_of_nonneg_left
      (show 1 ≤ t+s by linarith only [h,hs,ep_right.1]) Contact.a_pos.le]
  constructor
  · rw [Q_eq,Q_eq]; nlinarith only [h,hn]
  · rw [← sub_nonpos,kd_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) he

private lemma between {u : ℝ} (hs : Hit b j F s) (ht : Hit b j F t) (hu : u ∈ Icc s t) :
    Hit b j (Contact.height u) u := by
  cases j
  · have hv : t < 0 := ht.side
    have h : u < 0 := hu.2.trans_lt hv
    obtain ⟨hl,hk⟩ := rising hu.1 h.le
    obtain ⟨hr,hw⟩ := rising hu.2 hv.le
    refine ⟨h,hs.pos.trans_le hl,hw.trans_lt ht.neg,rfl,?_⟩
    cases b
    · exact ⟨hr.trans_lt ht.edge.1,ht.edge.2.trans_le (neg_le_neg hw)⟩
    · exact ⟨hs.edge.1.trans_le hl,(neg_le_neg hk).trans_lt hs.edge.2⟩
  · have hv : 0 < s := hs.side
    have h := hs.right.le
    obtain ⟨hl,hk⟩ := falling hu.1 h
    obtain ⟨hr,hw⟩ := falling hu.2 (h.trans hu.1)
    refine ⟨hv.trans_le hu.1,ht.pos.trans_le hr,hk.trans_lt hs.neg,rfl,?_⟩
    cases b
    · exact ⟨hl.trans_lt hs.edge.1,hs.edge.2.trans_le (neg_le_neg hk)⟩
    · exact ⟨ht.edge.1.trans_le hr,(neg_le_neg hw).trans_lt ht.edge.2⟩

theorem Hit.wall_der (h : Hit b j F t) :
    HasDerivAt Contact.height (LowChord.slope t/(Chart.m*K t)) t := by
  apply (((qd t).log h.pos.ne').add (((kd t).log h.neg.ne).div_const Chart.m)).congr_deriv
  unfold LowChord.slope
  field_simp [Chart.m_pos.ne',h.pos.ne',h.neg.ne]

theorem Hit.deriv_ne (h : Hit b j F t) : deriv Contact.height t ≠ 0 := by
  rw [h.wall_der.deriv]
  exact div_ne_zero h.slope_ne (mul_ne_zero Chart.m_pos.ne' h.neg.ne)

private theorem impossible (hs : Hit b j F s) (ht : Hit b j F t) (h : s < t) : False := by
  have hd (u : ℝ) (hu : u ∈ Icc s t) := (between hs ht hu).wall_der.differentiableAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope Contact.height h
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
  rw [ht.level,hs.level,sub_self,zero_div] at he
  exact (between hs ht (Ioo_subset_Icc_self hu)).deriv_ne he

theorem Hit.unique (hs : Hit b j F s) (ht : Hit b j F t) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (impossible hs ht h).elim
  · exact h
  · exact (impossible ht hs h).elim

theorem Hit.eq (h : Hit b j F t) : x b j F = t :=
  (Classical.epsilon_spec (p:=Hit b j F) ⟨t,h⟩).unique h

private theorem wall_analytic (h : Hit b j F t) : AnalyticAt ℝ Contact.height t := by
  have hq : AnalyticAt ℝ Q t := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hk : AnalyticAt ℝ K t := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  have he : Contact.height = (fun u => Real.log (Q u)+Real.log (-K u)/Chart.m) := by
    funext u
    rw [Real.log_neg_eq_log]
    rfl
  rw [he]
  exact (hq.log h.pos).add ((hk.neg.log (neg_pos.mpr h.neg)).div_const)

private theorem persists (h : Hit b j F t) : ∀ᶠ u in 𝓝 t, Hit b j (Contact.height u) u := by
  have hq := (qd t).continuousAt
  have hk := (kd t).continuousAt
  have hs : ∀ᶠ u in 𝓝 t, if j then 0 < u else u < 0 := by
    cases j
    · exact gt_mem_nhds h.side
    · exact lt_mem_nhds h.side
  have hd : ∀ᶠ u in 𝓝 t, Edge b (Q u) (-K u) := by
    cases b
    · exact (hq.eventually (gt_mem_nhds h.edge.1)).and (hk.neg.eventually (lt_mem_nhds h.edge.2))
    · exact (hq.eventually (lt_mem_nhds h.edge.1)).and (hk.neg.eventually (gt_mem_nhds h.edge.2))
  filter_upwards [hs,hq.eventually (lt_mem_nhds h.pos),hk.eventually (gt_mem_nhds h.neg),hd]
    with u h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,rfl,h₄⟩

private theorem inverse (h : Hit b j F t) :
    AnalyticAt ℝ (x b j) F ∧ HasDerivAt (x b j) (Chart.m*K t/LowChord.slope t) F := by
  have ha := wall_analytic h
  have hd := ha.hasStrictDerivAt
  have hn := h.deriv_ne
  let g := hd.localInverse _ _ _ hn
  have hg : AnalyticAt ℝ g F := by rw [← h.level]; exact ha.analyticAt_localInverse hn
  have he : g F = t := by rw [← h.level]; exact (hd.eventually_left_inverse hn).self_of_nhds
  have hr : ∀ᶠ z in 𝓝 F, Contact.height (g z) = z := by
    rw [← h.level]
    exact hd.eventually_right_inverse hn
  have hp : ∀ᶠ u in 𝓝 (g F), Hit b j (Contact.height u) u := by rw [he]; exact persists h
  have hj : x b j =ᶠ[𝓝 F] g := by
    filter_upwards [hr,hg.continuousAt.eventually hp] with z hz hi
    rw [hz] at hi
    exact hi.eq
  have hv : HasDerivAt g (deriv Contact.height t)⁻¹ F := by
    rw [← h.level]
    exact (hd.to_localInverse hn).hasDerivAt
  rw [h.wall_der.deriv,inv_div] at hv
  exact ⟨hg.congr hj.symm,hv.congr_of_eventuallyEq hj⟩

theorem Hit.x_der (h : Hit b j F t) :
    HasDerivAt (x b j) (Chart.m*K t/LowChord.slope t) F := (inverse h).2

theorem Hit.smooth (h : Hit b j F t) : ContDiffAt ℝ 1 (x b j) F := (inverse h).1.contDiffAt

#print axioms Hit.eq
#print axioms Hit.x_der
#print axioms Hit.smooth
end
end RingChord
