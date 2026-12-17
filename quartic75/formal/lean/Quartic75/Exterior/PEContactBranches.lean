import Quartic75.Exterior.PEContactSlope

/-! # Continuation of the nominal pairs -/
namespace PeakEarly.Locate
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
open PKChord.Move (gap det base base_der)
open PKChord (den)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

structure Pair (v w rate : ℝ → ℝ) (P : ℝ → ℝ → ℝ → Prop) (F : ℝ) : Prop where
  first : ContDiffAt ℝ 2 v F
  second : ContDiffAt ℝ 2 w F
  d1 : HasDerivAt v (rate (v F)) F
  d2 : HasDerivAt w (rate (w F)) F
  near : ∀ᶠ z in 𝓝 F, P z (v z) (w z)

private theorem wall_branch (hq : 0 < Q u) (hk : K u < 0) (hn : den u ≠ 0) (he : Contact.height u = F) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g (wallRate u) F ∧
      ∀ᶠ z in 𝓝 F, (0 < Q (g z) ∧ K (g z) < 0) ∧ Contact.height (g z) = z := by
  have hqc : ContDiffAt ℝ 2 Q u := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 2 K u := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  have hc : ContDiffAt ℝ 2 Contact.height u := (hqc.log hq.ne').add ((hkc.log hk.ne).div_const m)
  have hd := PKChord.Move.wall_der hq hk
  obtain ⟨g,hg,hp,hs,hv⟩ := branch hc hd
    (div_ne_zero hn (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hq.ne') hk.ne)) he
  rw [inv_div] at hs
  refine ⟨g,hg,hp,hs,?_⟩
  rw [← hg] at hq hk
  have h1 := (LateChord.Wall.qd (g F)).continuousAt.comp hp.continuousAt
  have h2 := (LateChord.Wall.kd (g F)).continuousAt.comp hp.continuousAt
  filter_upwards [hv,h1.eventually (lt_mem_nhds hq),h2.eventually (gt_mem_nhds hk)] with z hz h3 h4
  exact ⟨⟨h3,h4⟩,hz⟩

theorem walls (ht : Good F) : Pair l r wallRate Contacts F := by
  have hl : den (l F) ≠ 0 := by linarith only [(l_upper ht).1]
  have hr : den (r F) ≠ 0 := by linarith only [r_lower ht]
  obtain ⟨v,hv,cv,dv,pv⟩ := wall_branch ht.contacts.left.1 ht.contacts.left.2 hl ht.contacts.lo
  obtain ⟨w,hw,cw,dw,pw⟩ := wall_branch ht.contacts.right.1 ht.contacts.right.2 hr ht.contacts.hi
  have ha : v F < w F := by rw [hv,hw]; exact ht.contacts.order
  have hb : w F < 0 := hw ▸ ht.contacts.neg
  have hs : ∀ᶠ z in 𝓝 F, l z = v z ∧ r z = w z ∧ Contacts z (l z) (r z) := by
    filter_upwards [pv,pw,cv.continuousAt.eventually_lt cw.continuousAt ha,
      cw.continuousAt.eventually (gt_mem_nhds hb)] with z h1 h2 h3 h4
    have hc : Contacts z (v z) (w z) := ⟨h3,h4,h1.1,h2.1,h1.2,h2.2⟩
    have h5 : l z = v z := congrArg Prod.fst hc.eq
    have h6 : r z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  have ev : l =ᶠ[𝓝 F] v := hs.mono fun _ hz => hz.1
  have ew : r =ᶠ[𝓝 F] w := hs.mono fun _ hz => hz.2.1
  exact ⟨cv.congr_of_eventuallyEq ev,cw.congr_of_eventuallyEq ew,
    dv.congr_of_eventuallyEq ev,dw.congr_of_eventuallyEq ew,hs.mono fun _ hz => hz.2.2⟩

private theorem turn_branch (hu : 0 < u) (he : gap u = kAt F u) (hn : det u ≠ 0) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g (turnRate u) F ∧
      ∀ᶠ z in 𝓝 F, 0 < g z ∧ gap (g z) = kAt z (g z) := by
  have hh : 0 < gap u := he.symm ▸ Real.exp_pos _
  have hg : ContDiffAt ℝ 2 gap u := by unfold gap; fun_prop
  have hc : ContDiffAt ℝ 2 base u := (contDiffAt_id.log hu.ne').add ((hg.log hh.ne').div_const m)
  have hb : base u = F := by
    rw [base,he,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
    ring
  obtain ⟨g,hv,hp,hs,hw⟩ := branch hc (base_der hu hh)
    (div_ne_zero hn (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hh.ne') hu.ne')) hb
  rw [inv_div] at hs
  refine ⟨g,hv,hp,hs,?_⟩
  rw [← hv] at hu hh
  have hd := (PKChord.Move.gap_der (g F)).continuousAt.comp hp.continuousAt
  filter_upwards [hw,hp.continuousAt.eventually (lt_mem_nhds hu),hd.eventually (lt_mem_nhds hh)] with z h1 h2 h3
  refine ⟨h2,?_⟩
  have ha : z-Real.log (g z) = Real.log (gap (g z))/m := by unfold base at h1; linarith only [h1]
  rw [kAt,ha,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log (show 0 < gap (g z) from h3)]

theorem turns (ht : Good F) : Pair a b turnRate Turns F := by
  have hl : det (a F) ≠ 0 := by linarith only [(a_lower ht).1]
  have hr : det (b F) ≠ 0 := by linarith only [b_upper ht]
  obtain ⟨v,hv,cv,dv,pv⟩ := turn_branch (pos_a ht) ht.turns.lo hl
  obtain ⟨w,hw,cw,dw,pw⟩ := turn_branch (pos_b ht) ht.turns.hi hr
  have ha : v F < w F := by rw [hv,hw]; exact ht.turns.order
  have hs : ∀ᶠ z in 𝓝 F, a z = v z ∧ b z = w z ∧ Turns z (a z) (b z) := by
    filter_upwards [pv,pw,cv.continuousAt.eventually_lt cw.continuousAt ha] with z h1 h2 h3
    have hc : Turns z (v z) (w z) := ⟨h1.1,h3,h1.2,h2.2⟩
    have h5 : a z = v z := congrArg Prod.fst hc.eq
    have h6 : b z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  have ev : a =ᶠ[𝓝 F] v := hs.mono fun _ hz => hz.1
  have ew : b =ᶠ[𝓝 F] w := hs.mono fun _ hz => hz.2.1
  exact ⟨cv.congr_of_eventuallyEq ev,cw.congr_of_eventuallyEq ew,
    dv.congr_of_eventuallyEq ev,dw.congr_of_eventuallyEq ew,hs.mono fun _ hz => hz.2.2⟩

end
end PeakEarly.Locate
