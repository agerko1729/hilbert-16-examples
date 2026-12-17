import Quartic77.Full.FORealStable
import Quartic77.Full.FORealRooted
import Quartic77.Full.FOPart

/-! # Energy errors on a local projective panel -/
namespace Full77.CertReal
open Quartic77.Fixed Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

def Box.energyErr (P : Box) (j w : ℝ) := potential (P.t j) (P.lam j w)-(Chart.T+H w)
def Box.factor (P : Box) (j w : ℝ) := Chart.m*coeff.Q (P.t j) (P.lam j w)*coeff.K (P.t j) (P.lam j w)

namespace Box.Valid
variable {P : Box} {k : Label} {j w : ℝ} (b : P.Valid k)
include b

theorem energy_smooth (hj : j ∈ span) (hw : w ∈ wide) :
    ContDiffAt ℝ 2 (uncurry P.energyErr) (j,w) := by
  have ht : ContDiff ℝ 2 (fun p : ℝ × ℝ => P.t p.1) := by unfold Box.t; fun_prop
  have ha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 1-rat.J (P.t p.1)*P.lam p.1 p.2^2) (j,w) :=
    (contDiff_const.sub (((rat_good.J_smooth.of_le (by norm_num)).comp ht).mul
      (b.lam_smooth.pow 2))).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 1-rat.L (P.t p.1)*P.lam p.1 p.2^2) (j,w) :=
    (contDiff_const.sub (((rat_good.L_smooth.of_le (by norm_num)).comp ht).mul
      (b.lam_smooth.pow 2))).contDiffAt
  have hd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Chart.T+H p.2) (j,w) := by unfold H; fun_prop
  exact ((ha.log (b.safe hj hw).Q_pos.ne').add
    ((hc.log (b.safe hj hw).K_pos.ne').div_const Chart.m)).sub hd

theorem energy_w (hj : j ∈ span) (hw : w ∈ wide) :
    d2 P.energyErr j w = -radial (P.t j) (P.lam j w)*d2 P.lam j w-4*a^2 :=
  (((b.safe hj hw).val_der.comp w (diffW b.lam_smooth).hasDerivAt).sub
    ((H_der w).const_add Chart.T)).deriv

theorem factor_w (hj : j ∈ span) (hw : w ∈ wide) :
    P.factor j w*d2 P.energyErr j w = -P.anchor j w := by
  rw [b.energy_w hj hw, Box.factor,Box.anchor,Coeff.anchor,den_eq]
  change Chart.m*_ * _ * _ = -(2*_ * _ * _ + 4*a^2*Chart.m*_ * _)
  unfold radial Radial.speed
  rw [← Q_eq,← K_eq]
  have hq : coeff.Q (P.t j) (P.lam j w) ≠ 0 := by rw [Q_eq]; exact (b.safe hj hw).Q_pos.ne'
  have hk : coeff.K (P.t j) (P.lam j w) ≠ 0 := by rw [K_eq]; exact (b.safe hj hw).K_pos.ne'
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

theorem factor_event (hj : j ∈ span) (hw : w ∈ wide) :
    (fun z => P.factor j z*d1 P.energyErr j z) =ᶠ[𝓝 w] (fun z => -P.lam j z*P.turn j z) := by
  have hs := b.safe hj hw
  have hq (s : ℝ) : ContinuousAt (fun z => 1-s*P.lam j z^2) w :=
    continuousAt_const.sub (continuousAt_const.mul ((diffW b.lam_smooth).continuousAt.pow 2))
  filter_upwards [(hq _).eventually_ne hs.Q_pos.ne',(hq _).eventually_ne hs.K_pos.ne'] with v hv hu
  exact b.factor_j hv hu

theorem turn_diff : DifferentiableAt ℝ (P.turn j) w := by
  have hv : DifferentiableAt ℝ (P.lam j) w := diffW b.lam_smooth
  have hd : DifferentiableAt ℝ (d1 P.lam j) w := diffD b.lam_smooth
  unfold Box.turn Coeff.turn Coeff.den Coeff.Q Coeff.K Coeff.sq
  fun_prop

end Box.Valid
end
end Full77.CertReal
