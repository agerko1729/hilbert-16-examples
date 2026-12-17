import Quartic75.Exterior.PKContactBase

/-! # The peak parameter domain is open -/
namespace PKChord
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}

namespace Move

private theorem unique {i : Bool} {v : ℝ} (ha : a l < b l) (hv : v ∈ Icc (0:ℝ) 1)
    (he : z l v = Q (x i l)) : y i l = v := by
  have hy : y i l ∈ Icc (0:ℝ) 1 ∧ z l (y i l) = Q (x i l) :=
    Classical.epsilon_spec (p:=fun s => s ∈ Icc (0:ℝ) 1 ∧ z l s = Q (x i l)) ⟨v,hv,he⟩
  exact (zz_anti ha).injOn hy.1 hv (hy.2.trans he.symm)

theorem ordinates (ht : Good l) (i : Bool) :
    DifferentiableAt ℝ (y i) l ∧ (∀ᶠ u in 𝓝 l, z u (y i u) = Q (x i u)) := by
  let r := fun u => (b u-Q (x i u))/(b u-a u)
  have ha := ht.a_der
  have hb := (b_der l).differentiableAt
  have hq := (LateChord.Wall.qd (x i l)).differentiableAt.comp l (ht.x_der i)
  have hp := (sub_pos.mpr ht.turns.order).ne'
  have hd : DifferentiableAt ℝ r l := (hb.sub hq).div (hb.sub ha) hp
  have he : H (y i l) = r l := by
    apply (eq_div_iff hp).mpr
    have ee := ht.marks i
    unfold z zz at ee
    linarith only [ee]
  have hs : y i l ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith only [(ht.y_size i).1],by linarith only [(ht.y_size i).2]⟩
  have hn : deriv H (y i l) ≠ 0 := by rw [(H_der _).deriv]; exact (mul_pos (by norm_num) (t_pos hs)).ne'
  obtain ⟨g,hg,dg,pg⟩ := inverse (by unfold H; fun_prop) hn hd he
  rw [← hg] at hs
  have hc : ∀ᶠ u in 𝓝 l, y i u = g u ∧ z u (y i u) = Q (x i u) := by
    filter_upwards [pg,dg.continuousAt.eventually (isOpen_Ioo.mem_nhds hs),
      ha.continuousAt.eventually_lt hb.continuousAt ht.turns.order] with u h1 h2 h3
    have h4 : z u (g u) = Q (x i u) := by
      have hx := (eq_div_iff (sub_pos.mpr h3).ne').mp h1
      unfold z zz
      linarith only [hx]
    have h5 := unique h3 (Ioo_subset_Icc_self h2) h4
    exact ⟨h5,by rwa [h5]⟩
  exact ⟨dg.congr_of_eventuallyEq (hc.mono fun _ hz => hz.1),hc.mono fun _ hz => hz.2⟩

theorem den_diff (u : ℝ) : DifferentiableAt ℝ den u := by
  open LateChord.Wall in
  exact ((qd u).differentiableAt.mul (kd2 u).differentiableAt).add
    (((kd u).differentiableAt.const_mul Chart.m).mul (qd2 u).differentiableAt)

end Move

theorem Good.y_der (ht : Good l) (i : Bool) : DifferentiableAt ℝ (y i) l := (Move.ordinates ht i).1

theorem Good.eventually (ht : Good l) : ∀ᶠ u in 𝓝 l, Good u := by
  have h1 := ht.a_der.continuousAt
  have h2 := (b_der l).continuousAt
  have h3 := (Move.gap_der (a l)).continuousAt.comp h1
  have h4 : ContinuousAt tau l := Real.continuous_exp.continuousAt
  have cx (i : Bool) := (ht.x_der i).continuousAt
  have cd (i : Bool) := (Move.den_diff (x i l)).continuousAt.comp (cx i)
  have cy (i : Bool) := (ht.y_der i).continuousAt
  filter_upwards [(Move.turn ht).2,(Move.both ht).2,h4.eventually (gt_mem_nhds ht.scale),
    h2.eventually (Ioo_mem_nhds ht.turn.1 ht.turn.2),h1.eventually (Ioo_mem_nhds ht.low.1 ht.low.2),
    h3.eventually (Ioo_mem_nhds ht.kleft.1 ht.kleft.2),
    (cx false).eventually (Ioo_mem_nhds ht.left.1 ht.left.2),
    (cx true).eventually (Ioo_mem_nhds ht.right.1 ht.right.2),
    (cd false).eventually (gt_mem_nhds ht.dl),(cd true).eventually (lt_mem_nhds ht.dr),
    (cy true).eventually (lt_mem_nhds ht.lower),(cy true).eventually_lt (cy false) ht.order,
    (cy false).eventually (gt_mem_nhds ht.upper),(Move.ordinates ht false).2,
    (Move.ordinates ht true).2] with u hu hc hh hb ha hk hl hr hd he hs ht' hv h0 h5
  exact ⟨hu,hc,hh,hb,ha,hk,hl,hr,hd,he,hs,ht',hv,fun i => by cases i <;> assumption⟩

end
end PKChord
