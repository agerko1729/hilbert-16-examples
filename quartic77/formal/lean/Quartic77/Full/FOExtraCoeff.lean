import Quartic77.Full.FOThetaCtrl
import Quartic77.Full.FOClear

/-! # Perturbation terms on ovals above the contact level -/
namespace Full77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem ell_ctrl (i : Bool) : Ctrl (fun _ => ang.ell i) (10^520) := by
  have hL : Ctrl (fun _ t h => Aux.L (y t h)) (10^110) :=
    (y_ctrl.add Coeff.d).mono (by norm_num)
  have hh : ∀ t h, h ∈ strip → 1/10^51 ≤ Aux.L (y t h) :=
    fun t _ hx => hx.1.le.trans (ang_good.clear t hx)
  have hi := hL.pinv (k:=10^51) (l:=160) (by norm_num) (fun _ => hh) (by norm_num)
  unfold Rays.ell
  simp only [div_eq_mul_inv]
  exact ((dy_ctrl i).pmul hi).pmono (by decide)

private lemma shift_pair {u w : ℝ → ℝ → ℝ} (hu : Ctrl (fun _ => u) (10^100))
    (hw : Ctrl (fun _ => w) (10^100)) : Ctrl (fun _ t h => Aux.shift (u t h) (w t h)) (10^110) :=
  ((Coeff.uU.mul hu).add (Coeff.uW.mul hw)).mono (by norm_num)

theorem shift_ctrl : Ctrl (fun _ => ang.shift) (10^330) := by
  unfold Rays.shift
  simp only [div_eq_mul_inv]
  exact ((shift_pair U_ctrl W_ctrl).pmul ki_ctrl).pmono (by decide)

theorem ds_ctrl (i : Bool) : Ctrl (fun _ => ang.ds i) (10^760) := by
  have hu := shift_pair (du_ctrl i) (dw_ctrl i)
  have hw := shift_ctrl.pmul (dk_ctrl i)
  unfold Rays.ds
  simp only [div_eq_mul_inv]
  exact ((hu.psub hw).pmul ki_ctrl).pmono (by decide)

theorem b_ctrl : Ctrl (fun _ t h => Aux.b (x t h)) (10^420) := by
  have hh := (Coeff.t5.neg.pack 1 (by norm_num)).pmul x_ctrl.psq.psq
  refine (hh.pmono (n:=420) (by decide)).congr ?_
  intro b t h _
  unfold Aux.b
  ring

theorem T_ctrl : Ctrl (fun _ t h => Aux.T (x t h)) (10^520) := by
  have h0 := Coeff.t0.pack 1 (by norm_num)
  have h1 := (Coeff.t1.pack 1 (by norm_num)).pmul x_ctrl
  have h3 := (Coeff.t3.pack 1 (by norm_num)).pmul (x_ctrl.psq.pmul x_ctrl)
  have h5 := (Coeff.t5.pack 1 (by norm_num)).pmul (x_ctrl.psq.psq.pmul x_ctrl)
  have hh := ((h0.padd h1).padd h3).padd h5
  refine (hh.pmono (n:=520) (by decide)).congr ?_
  intro b t h _
  unfold Aux.T
  ring

private lemma lin {u v w : ℝ} (hu : |u| ≤ 20000) (hv : |v| ≤ 20000) (hw : |w| ≤ 20000) :
    Ctrl (fun _ t h => u+v*Q t h+w*K t h) (10^110) :=
  (((Ctrl.const hu).add ((Ctrl.const hv).mul Q_ctrl)).add ((Ctrl.const hw).mul K_ctrl)).mono
    (by norm_num)

theorem corr_ctrl (i : Bool) : Ctrl (fun _ => ang.corr i) (10^900) := by
  have hh : |(Data.r0:ℝ)| ≤ 20000 ∧ |(Data.r1:ℝ)| ≤ 20000 ∧ |(Data.r2:ℝ)| ≤ 20000 ∧
      |(Data.s0:ℝ)| ≤ 20000 ∧ |(Data.s1:ℝ)| ≤ 20000 ∧ |(Data.s2:ℝ)| ≤ 20000 := by
    exact_mod_cast Data.correction_sizes
  obtain ⟨r₀,r₁,r₂,s₀,s₁,s₂⟩ := hh
  have hr := (W_ctrl.pmul (lin r₀ r₁ r₂)).pmul (du_ctrl i)
  have hs := (U_ctrl.pmul (lin s₀ s₁ s₂)).pmul (dw_ctrl i)
  unfold Rays.corr
  simp only [div_eq_mul_inv]
  exact ((hr.padd hs).pmul abi_ctrl).pmono (by decide)

end
end Full77
