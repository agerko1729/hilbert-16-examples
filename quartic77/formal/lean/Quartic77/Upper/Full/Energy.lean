import Quartic77.Upper.Full.Clearance
import Quartic77.Full.FORealTransport

/-! A posteriori energy and radius bounds at a single level.
These estimates do not involve the distance to either wall. -/
namespace Full77.Upper
noncomputable section
open Quartic77.Fixed CertReal Set Function
set_option autoImplicit false

structure Panel (P : Box) (k : Label) (w δ : ℝ) : Prop where
  order : P.Ordered
  lam_smooth : ContDiff ℝ 2 (uncurry P.lam)
  A_smooth : ContDiff ℝ 2 (uncurry P.A)
  F_smooth : ContDiff ℝ 2 (uncurry P.F)
  safe : ∀ j ∈ span, SafeAt (P.t j) (P.lam j w)
  ld_size : ∀ j ∈ span, |d1 P.lam j w| ≤ 5
  A_size : ∀ j ∈ span, |P.A j w| ≤ 10^6
  Ad_size : ∀ j ∈ span, |d1 P.A j w| ≤ 10^6
  Fd_size : ∀ j ∈ span, |d1 P.F j w| ≤ 10^6
  turn : ∀ j ∈ span, |P.turn j w| ≤ δ
  gauge : ∀ j ∈ span, |P.gauge j w| ≤ δ
  score : ∀ j ∈ span, |P.score k j w| ≤ δ

structure Edge (w δ : ℝ) (P Q : Box) : Prop where
  meet : P.hi=Q.lo
  lam : |P.lam 1 w-Q.lam (-1) w| ≤ δ
  A : |P.A 1 w-Q.A (-1) w| ≤ δ

structure Checked (T : Tree) (k : Label) (w δ : ℝ) : Prop where
  within : H w ∈ band
  tiny : δ ≤ 1/10^80
  count : T.size ≤ 1000
  first : T.first.lo = -1
  last : T.last.hi = 1
  panel : ∀ P, T.Has P → Panel P k w δ
  join : T.Rel (Edge w δ)
  anchor : ∃ P j, T.Has P ∧ j ∈ span ∧ |P.energyErr j w| ≤ 5*δ
  odd : |T.first.A (-1) w + T.last.A 1 w| ≤ δ

variable {P Q : Box} {T : Tree} {k : Label} {t j x y w δ : ℝ}

theorem Checked.nonneg (h : Checked T k w δ) : 0 ≤ δ := (abs_nonneg _).trans h.odd

theorem true_safe (ht : t ∈ span) (h : H w ∈ band) : SafeAt t (lam t w) := by
  have h₀ := rat_good.QK_bounds t h
  have hu := (Radius.spec (rat_good.C_bounds t) h).1
  have hj := J_range ht
  have hl := L_range ht
  rw [J_eq] at hj
  rw [L_eq] at hl
  have hv : 0 < lam t w := rat_good.lam_pos t h
  have ha : 2/10 ≤ (lam t w)^2 := by
    rw [lam,rat_good.lam_sq t h,le_div_iff₀ (rat_good.pos t)]
    linarith only [hu.1,hj.2]
  have hb : (lam t w)^2 ≤ 12/10 := by
    rw [lam,rat_good.lam_sq t h,div_le_iff₀ (rat_good.pos t)]
    linarith only [hu.2,hj.1]
  refine ⟨(le_trans (by norm_num) hj.1),hj.2.trans (by norm_num),hl.1,hl.2,?_,?_,?_,?_⟩
  · nlinarith only [ha,hv]
  · nlinarith only [hb]
  · rw [lam,← rat.Q_eq]; linarith only [h₀.1]
  · rw [lam,← rat.K_eq]; linarith only [h₀.2.2.1]

namespace Panel
variable (b : Panel P k w δ)
include b

theorem factor (hj : j∈span) : 1 ≤ P.factor j w := by
  let t := P.t j
  let v := P.lam j w
  have hs : SafeAt t v := b.safe j hj
  have hq : 9/10 ≤ coeff.Q t v := by rw [Q_eq]; exact hs.Qlo
  have hk : 5/100 ≤ coeff.K t v := by rw [K_eq]; exact hs.Klo
  have ha := mul_le_mul Chart.m_bounds.1.le hq (by norm_num) Chart.m_pos.le
  have hb := mul_le_mul ha hk (by norm_num) (show 0 ≤ Chart.m*coeff.Q t v by linarith only [ha])
  change 1 ≤ Chart.m*coeff.Q t v*coeff.K t v
  linarith only [hb]

theorem energy_smooth (hj : j ∈ span) :
    ContDiffAt ℝ 2 (uncurry P.energyErr) (j,w) := by
  have ht : ContDiff ℝ 2 (fun p : ℝ × ℝ => P.t p.1) := by unfold Box.t; fun_prop
  have ha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 1-rat.J (P.t p.1)*P.lam p.1 p.2^2) (j,w) :=
    (contDiff_const.sub (((rat_good.J_smooth.of_le (by norm_num)).comp ht).mul
      (b.lam_smooth.pow 2))).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 1-rat.L (P.t p.1)*P.lam p.1 p.2^2) (j,w) :=
    (contDiff_const.sub (((rat_good.L_smooth.of_le (by norm_num)).comp ht).mul
      (b.lam_smooth.pow 2))).contDiffAt
  have hd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Chart.T+H p.2) (j,w) := by unfold H; fun_prop
  exact ((ha.log (b.safe j hj).Q_pos.ne').add
    ((hc.log (b.safe j hj).K_pos.ne').div_const Chart.m)).sub hd

theorem energy_w (hj : j ∈ span) :
    d2 P.energyErr j w = -radial (P.t j) (P.lam j w)*d2 P.lam j w-4*a^2 :=
  (((b.safe j hj).val_der.comp w (diffW b.lam_smooth).hasDerivAt).sub
    ((H_der w).const_add Chart.T)).deriv

theorem factor_w (hj : j ∈ span) :
    P.factor j w*d2 P.energyErr j w = -P.anchor j w := by
  rw [b.energy_w hj, Box.factor,Box.anchor,Coeff.anchor,den_eq]
  change Chart.m*_ * _ * _ = -(2*_ * _ * _ + 4*a^2*Chart.m*_ * _)
  unfold radial Radial.speed
  rw [← Q_eq,← K_eq]
  have hq : coeff.Q (P.t j) (P.lam j w) ≠ 0 := by rw [Q_eq]; exact (b.safe j hj).Q_pos.ne'
  have hk : coeff.K (P.t j) (P.lam j w) ≠ 0 := by rw [K_eq]; exact (b.safe j hj).K_pos.ne'
  field_simp [Chart.m_pos.ne',hq,hk]
  ring

private theorem factor_j (hq : 1-rat.J (P.t j)*P.lam j w^2 ≠ 0)
    (hk : 1-rat.L (P.t j)*P.lam j w^2 ≠ 0) :
    P.factor j w*d1 P.energyErr j w = -P.lam j w*P.turn j w := by
  have hv := d1_has ((b.lam_smooth.contDiffAt (x:=(j,w))).differentiableAt (by norm_num))
  have ha := (rat_good.J_smooth.differentiable (by norm_num) (P.t j)).hasDerivAt.comp j (P.t_der j)
  have hc := (rat_good.L_smooth.differentiable (by norm_num) (P.t j)).hasDerivAt.comp j (P.t_der j)
  have h₁ := ((ha.mul (hv.pow 2)).const_sub 1).log hq
  have h₂ := ((hc.mul (hv.pow 2)).const_sub 1).log hk
  have hd := ((h₁.add (h₂.div_const Chart.m)).sub_const (Chart.T+H w)).deriv
  change d1 P.energyErr j w = _ at hd
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    ← Q_eq,← K_eq] at hd
  rw [← Q_eq] at hq
  rw [← K_eq] at hk
  rw [hd,Box.factor,Box.turn,Coeff.turn,den_eq,Jd_eq,Ld_eq]
  rw [show coeff.m = Chart.m from rfl]
  field_simp [Chart.m_pos.ne',hq,hk]
  ring

theorem energy_turn (hj : j∈span) : |d1 P.energyErr j w| ≤ 2*δ := by
  have hs := b.safe j hj
  have he := b.factor_j hs.Q_pos.ne' hs.K_pos.ne'
  calc
    _ ≤ P.factor j w*|d1 P.energyErr j w| :=
      le_mul_of_one_le_left (abs_nonneg _) (b.factor hj)
    _ = |-P.lam j w*P.turn j w| := by
      rw [← he,abs_mul,abs_of_nonneg (zero_le_one.trans (b.factor hj))]
    _ ≤ _ := by
      rw [abs_mul,abs_neg,abs_of_pos hs.v_pos]
      exact mul_le_mul (by linarith only [hs.vhi]) (b.turn j hj) (abs_nonneg _) (by norm_num)

theorem osc (hx : x∈span) (hy : y∈span) : |P.energyErr x w-P.energyErr y w| ≤ 4*δ := by
  have hd (u : ℝ) (hu : u∈span) :=
    (d1_has ((b.energy_smooth hu).differentiableAt (by norm_num))).differentiableAt
  have he := span_osc hd (fun _ hu => b.energy_turn hu) hx hy
  linarith only [he]

end Panel

private theorem Edge.osc (a : Edge w δ P Q) (b : Panel P k w δ) (c : Panel Q k w δ) :
    |P.energyErr 1 w-Q.energyErr (-1) w| ≤ 4*δ := by
  have hv := b.safe 1 (by norm_num [span])
  have hu := c.safe (-1) (by norm_num [span])
  have he : Q.t (-1) = P.t 1 := by rw [Q.t_left,P.t_right,a.meet]
  rw [he] at hu
  rw [Box.energyErr,Box.energyErr,he,sub_sub_sub_cancel_right]
  exact (hv.dist hu).1.trans (mul_le_mul_of_nonneg_left a.lam (by norm_num))

theorem Checked.energy (h : Checked T k w δ) (hp : T.Has P) (hj : j∈span) :
    |P.energyErr j w| ≤ 10^4*δ := by
  obtain ⟨R,s,hr,hs,ha⟩ := h.anchor
  have hh := Tree.osc (f:=fun U z => U.energyErr z w) h.join
    (show 0 ≤ 4*δ by linarith only [h.nonneg])
    (fun U hu _ hx _ hy => (h.panel U hu).osc hx hy)
    (fun U V hu hv he => he.osc (h.panel U hu) (h.panel V hv)) hp hr hj hs
  have ht : (T.size:ℝ) ≤ 1000 := by exact_mod_cast h.count
  linarith only [mul_le_mul_of_nonneg_right ht h.nonneg,hh,ha,h.nonneg,
    abs_sub_abs_le_abs_sub (P.energyErr j w) (R.energyErr s w)]

theorem Checked.radius (h : Checked T k w δ) (hp : T.Has P) (hj : j∈span) :
    |P.lam j w-trueLam P j w| ≤ 10^6*δ := by
  have b := h.panel P hp
  have hs := true_safe (b.order.t_mem hj) h.within
  have hx : |P.lam j w-trueLam P j w| ≤
      25*|potential (P.t j) (P.lam j w)-potential (P.t j) (lam (P.t j) w)| :=
    ((b.safe j hj).dist hs).2.2
  rw [potential_true _ h.within] at hx
  change |P.lam j w-trueLam P j w| ≤ 25*|P.energyErr j w| at hx
  linarith only [hx,h.energy hp hj,h.nonneg]

end
end Full77.Upper
