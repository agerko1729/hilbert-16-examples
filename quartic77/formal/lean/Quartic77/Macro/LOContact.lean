import Quartic77.Macro.LOData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Differentiation of the two wall contacts in the height coordinate -/
namespace Low77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F t : ℝ}

export Late77 (slope wall_der)
export Late77.Wall (qd kd)

theorem Good.height (h : Good F) (j : Bool) : Contact.height (x j F) = F := by
  cases j
  · linarith only [h.contacts.left]
  · linarith only [h.contacts.right]

theorem Good.pos (h : Good F) (j : Bool) : 0 < Q (x j F) ∧ 0 < K (x j F) := by
  cases j
  · exact h.contacts.apos
  · exact h.contacts.bpos

theorem Good.slope_ne (h : Good F) (j : Bool) : slope (x j F) ≠ 0 := by
  have hm := Chart.m_pos
  obtain ⟨hq,hk⟩ := h.pos j
  have hxi : x j F ≠ Contact.xi := by
    cases j
    · exact h.contacts.a_lt.ne
    · exact h.contacts.b_gt.ne'
  have hi := Center77.Nominal.strict_tangent hq hk
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<9/10) Contact.xi_Q.1)
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) Contact.xi_K.1) hxi.symm
  have he : 2*Contact.R (x j F) = slope (x j F)*Q (x j F) := by
    unfold Contact.R slope Q' K'
    field_simp [hq.ne']
    ring
  intro hn
  rw [he,hn,zero_mul,zero_div,mul_zero,add_zero,Contact.contact_eq,h.height j] at hi
  linarith only [hi,h.range.1]

def vel (j : Bool) (F : ℝ) := Chart.m*K (x j F)/slope (x j F)

private theorem smooth (hq : 0 < Q t) (hk : 0 < K t) :
    ContDiffAt ℝ 1 Contact.height t := by
  have hqc : ContDiffAt ℝ 1 Q t := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 1 K t := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  exact (hqc.log hq.ne').add ((hkc.log hk.ne').div_const Chart.m)

private theorem branch (h : Good F) (j : Bool) :
    ∃ g : ℝ → ℝ, g F = x j F ∧ HasDerivAt g (vel j F) F ∧
      ∀ᶠ z in 𝓝 F, (0 < Q (g z) ∧ 0 < K (g z)) ∧ Contact.height (g z) = z := by
  obtain ⟨hq,hk⟩ := h.pos j
  have hf := (smooth hq hk).hasStrictDerivAt (by norm_num)
  rw [(wall_der hq hk).deriv] at hf
  have hn := div_ne_zero (h.slope_ne j) (mul_ne_zero Chart.m_pos.ne' hk.ne')
  let g := hf.localInverse _ _ _ hn
  have he : g F = x j F := by
    have hi := (hf.eventually_left_inverse hn).self_of_nhds
    rwa [h.height j] at hi
  have hd : HasDerivAt g (vel j F) F := by
    have hi := (hf.to_localInverse hn).hasDerivAt
    rwa [h.height j,inv_div] at hi
  refine ⟨g,he,hd,?_⟩
  have hv := hf.eventually_right_inverse hn
  rw [h.height j] at hv
  have hqc := (qd (g F)).continuousAt.comp hd.continuousAt
  have hkc := (kd (g F)).continuousAt.comp hd.continuousAt
  have hq' : 0 < Q (g F) := he ▸ hq
  have hk' : 0 < K (g F) := he ▸ hk
  filter_upwards [hv,hqc.eventually (lt_mem_nhds hq'),hkc.eventually (lt_mem_nhds hk')] with z hz h1 h2
  exact ⟨⟨h1,h2⟩,hz⟩

private theorem both (h : Good F) :
    (∀ j, HasDerivAt (x j) (vel j F) F) ∧ (∀ᶠ z in 𝓝 F, Good z) := by
  obtain ⟨a,ha,da,pa⟩ := branch h false
  obtain ⟨b,hb,db,pb⟩ := branch h true
  have ha' : a F < 0 := ha ▸ h.left
  have hb' : 1/100 < b F := hb ▸ h.right
  have ht : ContinuousAt (fun z => Chart.T-z) F := by fun_prop
  have hs : ∀ᶠ z in 𝓝 F, x false z = a z ∧ x true z = b z ∧ Good z := by
    filter_upwards [pa,pb,da.continuousAt.eventually (gt_mem_nhds ha'),
      db.continuousAt.eventually (lt_mem_nhds hb'),
      ht.eventually (Ioo_mem_nhds h.range.1 h.range.2)] with z h1 h2 h3 h4 h5
    have hc : Center77.Nominal.Contacts (Chart.T-z) (a z) (b z) :=
      ⟨by linarith only [h3,ChordForm.xi_range.1],by linarith only [h4,ChordForm.xi_range.2],
       h1.1,h2.1,by linarith only [h1.2],by linarith only [h2.2]⟩
    have h6 : x false z = a z := congrArg Prod.fst hc.endpoints
    have h7 : x true z = b z := congrArg Prod.snd hc.endpoints
    exact ⟨h6,h7,⟨by rwa [h6,h7],by rwa [h6],by rwa [h7],h5⟩⟩
  refine ⟨?_,hs.mono fun _ hz => hz.2.2⟩
  intro j
  cases j
  · exact da.congr_of_eventuallyEq (hs.mono fun _ hz => hz.1)
  · exact db.congr_of_eventuallyEq (hs.mono fun _ hz => hz.2.1)

theorem Good.x_has (h : Good F) (j : Bool) : HasDerivAt (x j) (vel j F) F :=
  (both h).1 j

theorem Good.x_der (h : Good F) (j : Bool) : DifferentiableAt ℝ (x j) F :=
  (h.x_has j).differentiableAt

theorem Good.eventually (h : Good F) : ∀ᶠ f in 𝓝 F, Good f := (both h).2

end
end Low77
