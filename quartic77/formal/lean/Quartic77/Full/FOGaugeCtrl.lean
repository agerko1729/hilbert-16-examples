import Quartic77.Full.FOGaugeCtrlBase
import Quartic77.Full.FOCtrlPrim
import Quartic77.Full.FOThetaCtrl

/-! # Bounds on the periodic correction used to compare full-oval returns -/
namespace Full77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Gauge
private theorem den_ctrl : Ctrl (fun _ => ang.den) (10^110) :=
  (((Coeff.m.mul J_ctrl).mul K_ctrl).add (L_ctrl.mul Q_ctrl)).mono (by norm_num)

private theorem turn_ctrl : Ctrl (fun _ t h => 2*ang.ab t h*ang.den t h) (10^330) :=
  (((Coeff.two.pack 1 (by norm_num)).pmul ab_ctrl).pmul den_ctrl).pmono (by decide)

private theorem turn_lower (t h : ℝ) (hh : h ∈ strip) : 1/10 ≤ 2*ang.ab t h*ang.den t h := by
  have h1 : 1/10 ≤ 2*ang.ab t h := by linarith only [ab_lower t hh]
  exact h1.trans (le_mul_of_one_le_right (le_trans (by norm_num) h1) (den_lower t h hh))

private theorem recip : Ctrl (fun _ t h => (2*ang.ab t h*ang.den t h)⁻¹) (10^670) :=
  (turn_ctrl.pinv (k:=10) (l:=6) (by norm_num) (fun _ => turn_lower) (by norm_num)).pmono (by decide)

private theorem curl_ctrl : Ctrl (fun _ t h => curl (U t h) (W t h)) (10^620) := by
  have h5 := Ctrl.const (by norm_num : |(5:ℝ)| ≤ 5)
  have hu := (Coeff.two.mul U_ctrl).mul (K_ctrl.add (Coeff.p.mul Q_ctrl))
  have hw := (Coeff.two.mul W_ctrl).mul (K_ctrl.add (Coeff.q.mul Q_ctrl))
  have hv := U_ctrl.mul ((Coeff.two.mul Coeff.a1).add ((h5.mul Coeff.a2).mul Q_ctrl))
  have hy := W_ctrl.mul ((Coeff.two.mul Coeff.a4).add ((h5.mul Coeff.a5).mul Q_ctrl))
  have h1 := (hu.pack 210 (by norm_num)).pmul ow_ctrl
  have h2 := (hw.pack 210 (by norm_num)).pmul ou_ctrl
  have h3 := ab_ctrl.pmul ((hv.add hy).pack 210 (by norm_num))
  exact ((h1.psub h2).psub h3).pmono (by decide)
end Gauge

theorem cur_ctrl : Ctrl (fun _ => ang.cur) (10^1310) := by
  have hd := (Coeff.m.mul Gauge.jac_ctrl).pack 5 (by norm_num)
  have ht := ((hd.pmul Gauge.curl_ctrl).pmul Gauge.recip).pmono (n:=1310) (by decide)
  exact ht.congr (fun _ _ _ _ => (div_eq_mul_inv _ _).symm)

theorem ev_ctrl : Ctrl (fun _ => ang.ev) (10^230) := by
  have hl (t h : ℝ) (hh : h ∈ strip) : 1/2 ≤ Q t h :=
    le_trans (by norm_num) (ang_good.QK_bounds t (strip_band hh)).1.le
  have hp := Q_ctrl.pinv (k:=2) (l:=4) (by norm_num) (fun _ => hl) (by norm_num)
  have hd := (Coeff.g.neg.mul Coeff.m).pack 6 (by norm_num)
  have ht := (hd.pmul hp).pmono (n:=230) (by decide)
  exact ht.congr (fun _ _ _ _ => (div_eq_mul_inv _ _).symm)

theorem odd_ctrl : Ctrl (fun _ => odd) (10^1311) :=
  cur_ctrl.prim.mono (by
    rw [show (10:ℝ)^1311=10*10^1310 from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _))

theorem gauge_ctrl : Ctrl (fun _ => gauge) G :=
  (odd_ctrl.padd ev_ctrl).mono (G_ge 1312 (by decide))

#print axioms gauge_ctrl
end
end Full77
