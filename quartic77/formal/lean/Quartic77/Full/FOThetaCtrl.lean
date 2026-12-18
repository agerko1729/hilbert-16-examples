import Quartic77.Full.FOCtrlPower
import Quartic77.Full.FOCtrlCart

/-! # Angular coefficients of the nominal differential -/
namespace Full77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem du_ctrl (i : Bool) : Ctrl (fun _ => ang.du i) (10^100) := by
  cases i
  · exact U1_ctrl
  · exact U2_ctrl

theorem dw_ctrl (i : Bool) : Ctrl (fun _ => ang.dw i) (10^100) := by
  cases i
  · exact W1_ctrl
  · exact W2_ctrl

theorem dx_ctrl (i : Bool) : Ctrl (fun _ => ang.dx i) (10^110) :=
  ((Coeff.c.mul (du_ctrl i)).add (Coeff.e.mul (dw_ctrl i))).mono (by norm_num)

theorem dy_ctrl (i : Bool) : Ctrl (fun _ => ang.dy i) (10^110) :=
  ((Coeff.e.neg.mul (du_ctrl i)).add (Coeff.c.mul (dw_ctrl i))).mono (by norm_num)

theorem dk_ctrl (i : Bool) : Ctrl (fun _ => ang.dk i) (10^210) := by
  have hu := (Coeff.p.mul U_ctrl).mul (du_ctrl i)
  have hw := (Coeff.q.mul W_ctrl).mul (dw_ctrl i)
  exact (Coeff.two.neg.mul (hu.add hw)).mono (by norm_num)

theorem ab_ctrl : Ctrl (fun _ => ang.ab) (10^210) := (Q_ctrl.pmul K_ctrl).pmono (by decide)

theorem ab_lower (t : ℝ) {h : ℝ} (hh : h ∈ strip) : 1/20 ≤ ang.ab t h := by
  have hu := ang_good.QK_bounds t (strip_band hh)
  exact le_trans (by norm_num) (mul_le_mul hu.1.le hu.2.2.1.le (by norm_num)
    (ang_good.Q_pos t (strip_band hh)).le)

theorem abi_ctrl : Ctrl (fun _ t h => (ang.ab t h)⁻¹) (10^440) :=
  (ab_ctrl.pinv (k:=20) (l:=6) (by norm_num) (fun _ t _ hh => ab_lower t hh) (by norm_num)).pmono
    (by decide)

theorem ki_ctrl : Ctrl (fun _ t h => (K t h)⁻¹) (10^210) := by
  have hk (t h : ℝ) (hh : h ∈ strip) : 1/20 ≤ K t h :=
    (show (1:ℝ)/20 ≤ 7/100 by norm_num).trans (ang_good.QK_bounds t (strip_band hh)).2.2.1.le
  exact (K_ctrl.pinv (k:=20) (l:=6) (by norm_num) (fun _ => hk) (by norm_num)).pmono (by decide)

private lemma a1_ctl : Ctrl (fun _ t h => Aux.A1 (Q t h)) (10^210) :=
  ((Coeff.a0.add (Coeff.a1.mul Q_ctrl)).add (Coeff.a2.mul Q_ctrl.sq)).mono (by norm_num)

private lemma a2_ctl : Ctrl (fun _ t h => Aux.A2 (Q t h)) (10^210) :=
  ((Coeff.a3.add (Coeff.a4.mul Q_ctrl)).add (Coeff.a5.mul Q_ctrl.sq)).mono (by norm_num)

private lemma mix_ctl : Ctrl (fun _ t h => Q t h*((Data.a2:ℝ)*W t h-(Data.a5:ℝ)*U t h)) (10^210) :=
  (Q_ctrl.mul ((Coeff.a2.mul W_ctrl).sub (Coeff.a5.mul U_ctrl))).mono (by norm_num)

theorem ou_ctrl : Ctrl (fun _ t h => ou (U t h) (W t h)) (10^400) :=
  ((mix_ctl.pmul U_ctrl).psub a2_ctl).pmono (by decide)

theorem ow_ctrl : Ctrl (fun _ t h => ow (U t h) (W t h)) (10^400) :=
  ((mix_ctl.pmul W_ctrl).padd a1_ctl).pmono (by decide)

theorem n_ctrl (i : Bool) : Ctrl (fun _ => ang.n i) (10^1000) := by
  have hu := ou_ctrl.pmul (du_ctrl i)
  have hw := ow_ctrl.pmul (dw_ctrl i)
  unfold Rays.n
  simp only [div_eq_mul_inv]
  exact ((hu.padd hw).pmul abi_ctrl).pmono (by decide)

theorem mu_ctrl (i : Bool) : Ctrl (fun _ => ang.mu i) (10^1010) := by
  have hh := ((Coeff.g.pack 1 (by norm_num)).pmul (dk_ctrl i)).pmul abi_ctrl
  unfold Rays.mu
  simp only [div_eq_mul_inv]
  exact ((n_ctrl i).psub hh).pmono (by decide)

end
end Full77
