import Quartic75.Deep.DPContactSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Local continuation of the two wall contacts

The globally selected contacts agree locally with the two separate inverse
branches of the height. The strict inequalities defining Good persist there.
-/
namespace DeepChord
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {t l : ℝ}

theorem Good.height (ht : Good l) (i : Bool) :
    Contact.height (x i l) = Chart.T - h l := by
  cases i
  · exact ht.contacts.left
  · exact ht.contacts.right

theorem Good.slope_ne (ht : Good l) (i : Bool) : slope (x i l) ≠ 0 :=
  abs_pos.mp (by linarith only [ht.sl i,(ht.K_bounds i).1])

namespace Wall

export LateChord.Wall (vel)

private theorem smooth (hq : 0 < Q t) (hk : 0 < K t) :
    ContDiffAt ℝ 1 Contact.height t := by
  have hqc : ContDiffAt ℝ 1 Q t := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 1 K t := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  exact (hqc.log hq.ne').add ((hkc.log hk.ne').div_const Chart.m)

private theorem branch (ht : Good l) (i : Bool) :
    ∃ g : ℝ → ℝ, g l = x i l ∧ HasDerivAt g (vel i l) l ∧
      ∀ᶠ z in 𝓝 l, (0 < Q (g z) ∧ 0 < K (g z)) ∧ Contact.height (g z) = Chart.T - h z := by
  have hq := Qp (ht.x_mem i)
  have hk := (ht.K_bounds i).1
  have hf := (smooth hq hk).hasStrictDerivAt (by norm_num)
  rw [(wall_der hq hk).deriv] at hf
  have hn := div_ne_zero (ht.slope_ne i) (mul_ne_zero Chart.m_pos.ne' hk.ne')
  let f := hf.localInverse _ _ _ hn
  let g := fun z => f (Chart.T - h z)
  have he : g l = x i l := by
    unfold g
    rw [← ht.height i]
    exact (hf.eventually_left_inverse hn).self_of_nhds
  have hj := (h_der' l).const_sub Chart.T
  have hi := (hf.to_localInverse hn).hasDerivAt
  rw [ht.height i] at hi
  have hd : HasDerivAt g (vel i l) l := by
    apply (hi.comp l hj).congr_deriv
    unfold vel
    field_simp [Chart.m_pos.ne',ht.slope_ne i]
  refine ⟨g,he,hd,?_⟩
  have hv := hf.eventually_right_inverse hn
  rw [ht.height i] at hv
  have hp := hj.continuousAt.eventually hv
  have hc := hd.continuousAt
  have hqc := (qd (g l)).continuousAt.comp hc
  have hkc := (kd (g l)).continuousAt.comp hc
  have hq' : 0 < Q (g l) := he ▸ hq
  have hk' : 0 < K (g l) := he ▸ hk
  filter_upwards [hp,hqc.eventually (lt_mem_nhds hq'),hkc.eventually (lt_mem_nhds hk')] with z hz h1 h2
  exact ⟨⟨h1,h2⟩,hz⟩

theorem both (ht : Good l) :
    (∀ i, HasDerivAt (x i) (vel i l) l) ∧
    (∀ᶠ z in 𝓝 l, Center75.Nominal.Contacts (h z) (x false z) (x true z)) := by
  obtain ⟨a,ha,da,pa⟩ := branch ht false
  obtain ⟨b,hb,db,pb⟩ := branch ht true
  have ha' : a l < Contact.xi := ha ▸ ht.contacts.a_lt
  have hb' : Contact.xi < b l := hb ▸ ht.contacts.b_gt
  have hs : ∀ᶠ z in 𝓝 l, x false z = a z ∧ x true z = b z ∧
      Center75.Nominal.Contacts (h z) (x false z) (x true z) := by
    filter_upwards [pa,pb,da.continuousAt.eventually (gt_mem_nhds ha'),
      db.continuousAt.eventually (lt_mem_nhds hb')] with z h1 h2 h3 h4
    have hc : Center75.Nominal.Contacts (h z) (a z) (b z) :=
      ⟨h3,h4,h1.1,h2.1,h1.2,h2.2⟩
    have h5 : x false z = a z := congrArg Prod.fst hc.endpoints
    have h6 : x true z = b z := congrArg Prod.snd hc.endpoints
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  refine ⟨?_,hs.mono fun _ hz => hz.2.2⟩
  intro i
  cases i
  · exact da.congr_of_eventuallyEq (hs.mono fun _ hz => hz.1)
  · exact db.congr_of_eventuallyEq (hs.mono fun _ hz => hz.2.1)

end Wall

theorem Good.x_has (ht : Good l) (i : Bool) : HasDerivAt (x i) (Wall.vel i l) l :=
  (Wall.both ht).1 i

theorem Good.x_der (ht : Good l) (i : Bool) : DifferentiableAt ℝ (x i) l :=
  (ht.x_has i).differentiableAt

theorem Good.r_pos (ht : Good l) : 0 < r l := lt_trans (by norm_num) ht.turn.1

theorem Good.y_pos (ht : Good l) (i : Bool) : 0 < y i l :=
  lt_trans (by norm_num) (ht.y_mem i).1

theorem Good.y_der (ht : Good l) (i : Bool) : DifferentiableAt ℝ (y i) l := by
  have hq := (Wall.qd (x i l)).differentiableAt.comp l (ht.x_der i)
  have hp : 0 < 1-Q (x i l)/r l := Real.sqrt_pos.mp (ht.y_pos i)
  exact ((hq.div (r_der l).differentiableAt ht.r_pos.ne').const_sub 1).sqrt hp.ne'

theorem Good.eventually (ht : Good l) : ∀ᶠ z in 𝓝 l, Good z := by
  have h1 := (ht.x_der false).continuousAt
  have h2 := (ht.x_der true).continuousAt
  have h3 := (Wall.kd (x true l)).continuousAt.comp h2
  have h4 : ContinuousAt tau l := Real.continuous_exp.continuousAt
  have h5 := (r_der l).continuousAt
  have h6 := (ht.y_der false).continuousAt
  have h7 := (ht.y_der true).continuousAt
  filter_upwards [(Wall.both ht).2,h1.eventually (Ioo_mem_nhds ht.left.1 ht.left.2),
    h2.eventually (Ioo_mem_nhds ht.right.1 ht.right.2),
    h3.eventually (Ioo_mem_nhds ht.rightK.1 ht.rightK.2),
    h4.eventually (gt_mem_nhds ht.scale),h5.eventually (Ioo_mem_nhds ht.turn.1 ht.turn.2),
    h6.eventually (lt_mem_nhds ht.lower),h6.eventually_lt h7 ht.order,
    h7.eventually (gt_mem_nhds ht.upper),
    h4.eventually (Ioo_mem_nhds ht.small.1 ht.small.2)] with z hc a b k t p m n u v
  exact ⟨hc,a,b,k,t,p,m,n,u,v⟩

end
end DeepChord
