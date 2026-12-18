import Quartic77.Full.FORealEnergy

/-! # Variation of the energy error and its first derivative within one panel -/
namespace Full77.CertReal
open Quartic77.Fixed Set Filter Function Full77.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false

private lemma negprod {a b : ℝ → ℝ} {w C D : ℝ} (h : Size C a w) (k : Size D b w)
    (u : DifferentiableAt ℝ a w) (v : DifferentiableAt ℝ b w) :
    Size (2*C*D) (fun z => -a z*b z) w := by
  have hc := (abs_nonneg _).trans h.val
  have hd := (abs_nonneg _).trans k.val
  constructor
  · have ha := prod h.val k.val
    rw [neg_mul,abs_neg]
    linarith only [mul_nonneg hc hd,ha]
  · have hr := (u.hasDerivAt.neg.mul v.hasDerivAt).deriv
    change deriv (fun z => -a z*b z) w = -deriv a w*b w+ -a w*deriv b w at hr
    rw [hr,neg_mul,neg_mul,← neg_add_rev,abs_neg]
    have hs := (abs_add_le _ _).trans (add_le_add (prod h.val k.der) (prod h.der k.val))
    linarith only [hs]

lemma span_osc {f : ℝ → ℝ} {C x y : ℝ}
    (df : ∀ j ∈ span, DifferentiableAt ℝ f j) (db : ∀ j ∈ span, |deriv f j| ≤ C)
    (hx : x ∈ span) (hy : y ∈ span) : |f x-f y| ≤ 2*C := by
  have he : |f x-f y| ≤ C*|x-y| :=
    Convex.norm_image_sub_le_of_norm_deriv_le df db (convex_Icc _ _) hy hx
  have hl : |x-y| ≤ 2 := abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  exact he.trans ((mul_le_mul_of_nonneg_left hl ((abs_nonneg _).trans (db x hx))).trans_eq (mul_comm _ _))

namespace Box.Valid
variable {P : Box} {k : Label} {j w : ℝ} (b : P.Valid k)
include b

theorem factor_bound (hj : j ∈ span) (hw : w ∈ wide) : Den 1 1 (P.factor j) w := by
  let t := P.t j
  let v := P.lam j w
  have hs : SafeAt t v := b.safe hj hw
  have hq : 9/10 ≤ coeff.Q t v := by rw [Q_eq]; exact hs.Qlo
  have hk : 5/100 ≤ coeff.K t v := by rw [K_eq]; exact hs.Klo
  have hQ : |coeff.Q t v| ≤ 1 := by rw [Q_eq,abs_of_pos hs.Q_pos]; exact hs.Qhi
  have hK : |coeff.K t v| ≤ 1 := by rw [K_eq,abs_of_pos hs.K_pos]; exact hs.Khi
  have hv : |v| ≤ 2 := by rw [abs_of_pos hs.v_pos]; linarith only [hs.vhi]
  have dv : HasDerivAt (P.lam j) (d2 P.lam j w) w := (diffW b.lam_smooth).hasDerivAt
  have dc (a : ℝ) := (((dv.mul dv).mul_const a).const_sub 1)
  have de : HasDerivAt (P.factor j) (-2*Chart.m*v*d2 P.lam j w*
      (coeff.J t*coeff.K t v+coeff.L t*coeff.Q t v)) w := by
    refine (((dc (coeff.J t)).const_mul Chart.m).mul (dc (coeff.L t))).congr_deriv ?_
    dsimp only [Pi.mul_apply,Coeff.Q,Coeff.K,Coeff.sq,v]
    ring
  refine Den.of_bounds (by norm_num) (by norm_num) de.differentiableAt ?_ ?_
  · change 1/1 ≤ Chart.m*coeff.Q t v*coeff.K t v
    have ha := mul_le_mul Chart.m_bounds.1.le hq (by norm_num) Chart.m_pos.le
    have hb := mul_le_mul ha hk (by norm_num) (show 0 ≤ Chart.m*coeff.Q t v by linarith only [ha])
    linarith only [hb]
  rw [de.deriv]
  have ha := prod (prod (prod (show |(-2:ℝ)| ≤ 2 by norm_num)
    (show |Chart.m| ≤ 3000 from m_abs)) hv) (b.lw_size j hj w hw)
  have ht : t ∈ span := b.order.t_mem hj
  have hb := (abs_add_le _ _).trans (add_le_add (prod (J_abs ht) hK) (prod (L_abs ht) hQ))
  exact (prod ha hb).trans (by norm_num)

theorem j_size (hj : j ∈ span) (hw : w ∈ dom) : Size (8*tol) (d1 P.energyErr j) w := by
  have hs := b.energy_smooth hj (dom_wide hw)
  have hg := (d2_has (d1_smooth hs).differentiableAt_one).differentiableAt
  have he := negprod (b.lam_bound hj hw) (b.turn j hj w hw) (diffW b.lam_smooth) b.turn_diff
  have hh := (b.factor_bound hj (dom_wide hw)).bound hg (he.congr (b.factor_event hj (dom_wide hw)))
  exact hh.mono (by linarith only [])

theorem error_osc (hw : w ∈ dom) {x y : ℝ} (hx : x ∈ span) (hy : y ∈ span) :
    |P.energyErr x w-P.energyErr y w| ≤ 16*tol ∧
    |d2 P.energyErr x w-d2 P.energyErr y w| ≤ 16*tol := by
  have hs (j : ℝ) (hj : j ∈ span) := b.energy_smooth hj (dom_wide hw)
  have hm (j : ℝ) (hj : j ∈ span) : |d1 (d2 P.energyErr) j w| ≤ 8*tol := by
    have he : d1 (d2 P.energyErr) j w = d2 (d1 P.energyErr) j w := parts_swap false true (hs j hj)
    rw [he]
    exact (b.j_size hj hw).der
  have ha := span_osc (fun j hj => (d1_has ((hs j hj).differentiableAt (by norm_num))).differentiableAt)
    (fun j hj => (b.j_size hj hw).val) hx hy
  have hb := span_osc (fun j hj => (d1_has (d2_smooth (hs j hj)).differentiableAt_one).differentiableAt) hm hx hy
  rw [show 16*tol=2*(8*tol) by ring]
  exact ⟨ha,hb⟩

end Box.Valid
end
end Full77.CertReal
