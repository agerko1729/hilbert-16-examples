import Quartic75.Exterior.PKHeight
import Quartic75.Exterior.PKGeomBase
import Quartic75.Late.LLContactX

/-! # Local branches of the peak wall contacts and the two turns -/
namespace PKChord
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {l u : ℝ}

theorem Good.wall_data (ht : Good l) (i : Bool) :
    0 < Q (x i l) ∧ K (x i l) < 0 ∧ Contact.height (x i l) = F l := by
  cases i
  · exact ⟨ht.contacts.left.1,ht.contacts.left.2,ht.contacts.lo⟩
  · exact ⟨ht.contacts.right.1,ht.contacts.right.2,ht.contacts.hi⟩

theorem Good.den_size (ht : Good l) (i : Bool) : 1/10 ≤ |den (x i l)| := by
  cases i
  · linarith only [ht.dl,neg_le_abs (den (x false l))]
  · exact ht.dr.le.trans (le_abs_self _)

theorem Good.den_ne (ht : Good l) (i : Bool) : den (x i l) ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) (ht.den_size i))

namespace Move
open LateChord.Wall (qd kd)
local notation "m" => Chart.m

theorem inverse {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f u) (hn : deriv f u ≠ 0)
    (hg : DifferentiableAt ℝ g l) (he : f u = g l) :
    ∃ j : ℝ → ℝ, j l = u ∧ DifferentiableAt ℝ j l ∧ ∀ᶠ z in 𝓝 l, f (j z) = g z := by
  have hd := hf.hasStrictDerivAt (by norm_num)
  let j := hd.localInverse _ _ _ hn
  have ha : j (g l) = u := by rw [← he]; exact (hd.eventually_left_inverse hn).self_of_nhds
  have hb := (hd.to_localInverse hn).hasDerivAt.differentiableAt
  have hc := hd.eventually_right_inverse hn
  rw [he] at hb hc
  exact ⟨j ∘ g,ha,hb.comp l hg,hg.continuousAt.eventually hc⟩

theorem wall_der (hq : 0 < Q u) (hk : K u < 0) :
    HasDerivAt Contact.height (den u / (m*Q u*K u)) u := by
  apply (((qd u).log hq.ne').add (((kd u).log hk.ne).div_const m)).congr_deriv
  unfold den
  field_simp [Chart.m_pos.ne',show LateChord.Q u ≠ 0 from hq.ne',
    show LateChord.K u ≠ 0 from hk.ne,hq.ne',hk.ne]
  ring

private theorem wall_smooth (hq : 0 < Q u) (hk : K u < 0) :
    ContDiffAt ℝ 1 Contact.height u := by
  have hqc : ContDiffAt ℝ 1 Q u := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 1 K u := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  exact (hqc.log hq.ne').add ((hkc.log hk.ne).div_const m)

private theorem branch (ht : Good l) (i : Bool) :
    ∃ g : ℝ → ℝ, g l = x i l ∧ DifferentiableAt ℝ g l ∧
      ∀ᶠ z in 𝓝 l, (0 < Q (g z) ∧ K (g z) < 0) ∧ Contact.height (g z) = F z := by
  obtain ⟨hq,hk,he⟩ := ht.wall_data i
  have hn : deriv Contact.height (x i l) ≠ 0 := by
    rw [(wall_der hq hk).deriv]
    exact div_ne_zero (ht.den_ne i) (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hq.ne') hk.ne)
  obtain ⟨g,ha,hb,hc⟩ := inverse (wall_smooth hq hk) hn
    (F_der (b_pos_of_scale ht.scale)).differentiableAt he
  refine ⟨g,ha,hb,?_⟩
  have h1 := (qd (g l)).continuousAt.comp hb.continuousAt
  have h2 := (kd (g l)).continuousAt.comp hb.continuousAt
  rw [← ha] at hq hk
  filter_upwards [hc,h1.eventually (lt_mem_nhds hq),h2.eventually (gt_mem_nhds hk)] with z hz h3 h4
  exact ⟨⟨h3,h4⟩,hz⟩

theorem both (ht : Good l) :
    (∀ i, DifferentiableAt ℝ (x i) l) ∧
    (∀ᶠ z in 𝓝 l, Peak75.Nominal.Contacts (F z) (x false z) (x true z)) := by
  obtain ⟨v,hv,dv,pv⟩ := branch ht false
  obtain ⟨w,hw,dw,pw⟩ := branch ht true
  have ha : v l < w l := by rw [hv,hw]; exact ht.contacts.order
  have hb : w l < 0 := hw ▸ ht.contacts.neg
  have hs : ∀ᶠ z in 𝓝 l, x false z = v z ∧ x true z = w z ∧
      Peak75.Nominal.Contacts (F z) (x false z) (x true z) := by
    filter_upwards [pv,pw,dv.continuousAt.eventually_lt dw.continuousAt ha,
      dw.continuousAt.eventually (gt_mem_nhds hb)] with z h1 h2 h3 h4
    have hc : Peak75.Nominal.Contacts (F z) (v z) (w z) :=
      ⟨h3,h4,h1.1,h2.1,h1.2,h2.2⟩
    have h5 : x false z = v z := congrArg Prod.fst hc.eq
    have h6 : x true z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  refine ⟨?_,hs.mono fun _ hz => hz.2.2⟩
  intro i
  cases i
  · exact dv.congr_of_eventuallyEq (hs.mono fun _ hz => hz.1)
  · exact dw.congr_of_eventuallyEq (hs.mono fun _ hz => hz.2.1)

def gap (u : ℝ) := q*(1-u)-1
def base (u : ℝ) := Real.log u + Real.log (gap u)/m
def det (u : ℝ) := m*gap u-q*u

theorem det_pos (ht : Good l) : 8 ≤ det (a l) := by
  change 8 ≤ m*kappa l-q*a l
  have hz := mul_le_mul Chart.m_bounds.1.le ht.kleft.1.le (by norm_num) Chart.m_pos.le
  have hs := mul_le_mul Chart.q_bounds.2.le ht.low.2.le ht.turns.pos.le (by norm_num)
  change q*a l ≤ _ at hs
  linarith only [hz,hs]

theorem base_eq (ht : Good l) : base (a l) = F l := by
  have he : gap (a l) = Peak75.Nominal.kAt (F l) (a l) := ht.turns.lo
  rw [base,he,Peak75.Nominal.kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring

theorem gap_der (u : ℝ) : HasDerivAt gap (-q) u := by
  apply ((((hasDerivAt_id' u).const_sub 1).const_mul q).sub_const 1).congr_deriv
  ring

theorem base_der (hu : 0 < u) (hv : 0 < gap u) :
    HasDerivAt base (det u/(m*gap u*u)) u := by
  apply (((hasDerivAt_id' u).log hu.ne').add (((gap_der u).log hv.ne').div_const m)).congr_deriv
  unfold det
  field_simp [Chart.m_pos.ne']
  ring

theorem gap_pos (ht : Good l) : 0 < gap (a l) := lt_trans (by norm_num) ht.kleft.1

theorem turn (ht : Good l) : DifferentiableAt ℝ a l ∧
    (∀ᶠ z in 𝓝 l, Peak75.Nominal.Turns (F z) (a z) (b z)) := by
  have hp := ht.turns.pos
  have hv := gap_pos ht
  have hf : ContDiffAt ℝ 1 base (a l) := by
    have he : ContDiffAt ℝ 1 gap (a l) := by unfold gap; fun_prop
    exact (contDiffAt_id.log hp.ne').add ((he.log hv.ne').div_const m)
  have hn : deriv base (a l) ≠ 0 := by
    rw [(base_der hp hv).deriv]
    exact (div_pos (lt_of_lt_of_le (by norm_num) (det_pos ht))
      (mul_pos (mul_pos Chart.m_pos hv) hp)).ne'
  obtain ⟨w,hw,dw,pw⟩ := inverse hf hn (F_der (b_pos_of_scale ht.scale)).differentiableAt (base_eq ht)
  have hc := dw.continuousAt
  have hd := (gap_der (w l)).continuousAt.comp hc
  have hu : w l < b l := hw ▸ ht.turns.order
  rw [← hw] at hp hv
  have hs : ∀ᶠ z in 𝓝 l, a z = w z ∧ Peak75.Nominal.Turns (F z) (a z) (b z) := by
    filter_upwards [pw,hc.eventually (lt_mem_nhds hp),hd.eventually (lt_mem_nhds hv),
      hc.eventually_lt (b_der l).continuousAt hu] with z hz h1 h2 h3
    have h4 : Peak75.Nominal.Turns (F z) (w z) (b z) := by
      refine ⟨h1,h3,?_,?_⟩
      · change gap (w z) = _
        rw [Peak75.Nominal.kAt,← hz,base,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',
          Real.exp_log (show 0 < gap (w z) from h2)]
      · change q*(1-b z)-1 = _
        rw [qb,Peak75.Nominal.kAt,F,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne']
        rfl
    have h5 : a z = w z := congrArg Prod.fst h4.eq
    exact ⟨h5,by rwa [h5]⟩
  exact ⟨dw.congr_of_eventuallyEq (hs.mono fun _ hz => hz.1),hs.mono fun _ hz => hz.2⟩

end Move

theorem Good.x_der (ht : Good l) (i : Bool) : DifferentiableAt ℝ (x i) l := (Move.both ht).1 i
theorem Good.a_der (ht : Good l) : DifferentiableAt ℝ a l := (Move.turn ht).1

end
end PKChord
