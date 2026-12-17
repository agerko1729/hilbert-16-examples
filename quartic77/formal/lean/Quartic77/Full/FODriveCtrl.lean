import Quartic77.Full.FOExtraCoeff

/-! # Positivity and uniform estimates for the scalar speed -/
namespace Full77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

private lemma perturb {n : ℕ} {f : Bool → ℝ → ℝ → ℝ} (hf : Ctrl f (10^n)) (hn : n ≤ 20000)
    (b : Bool) (t : ℝ) (hh : h ∈ strip) : |step b*f b t h| ≤ 1/10 :=
  Ctrl.small_product (Ctrl.step_small b) ((hf.toG hn).size b t h hh)

theorem factor_lower (b : Bool) (t : ℝ) (hh : h ∈ strip) : 1/2 ≤ factor b t h := by
  have hv : |step b*ang.shift t h| ≤ 1/10 := perturb shift_ctrl (by decide) b t hh
  unfold factor
  linarith only [(abs_le.mp hv).1]

theorem factor_pos (t : ℝ) (hh : h ∈ strip) : 0 < factor true t h :=
  lt_of_lt_of_le (by norm_num) (factor_lower true t hh)

theorem factor_ctrl : Ctrl factor (10^340) := by
  have h₁ := Coeff.one.pack 0 (by norm_num)
  have h₂ := Coeff.eps_ctrl.pack 0 (by norm_num)
  exact (h₁.padd (h₂.pmul shift_ctrl)).pmono (by decide)

theorem fInv_ctrl : Ctrl (fun b t h => (factor b t h)⁻¹) (10^690) :=
  (factor_ctrl.pinv (k:=2) (l:=3) (by norm_num)
    (fun b t _ hh => factor_lower b t hh) (by norm_num)).pmono (by decide)

theorem move_ctrl (i : Bool) : Ctrl (move i) (10^1500) := by
  have hi := fInv_ctrl.pmul (Coeff.im.pack 0 (by norm_num))
  unfold move
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact ((ell_ctrl i).padd ((ds_ctrl i).pmul hi)).pmono (by decide)

theorem extra_ctrl (i : Bool) : Ctrl (extra i) (10^2300) := by
  have hx := b_ctrl.pmul (dx_ctrl i)
  have hy := T_ctrl.pmul (ell_ctrl i)
  have hu := (corr_ctrl i).padd ((hx.padd hy).pmul abi_ctrl)
  have hv := shift_ctrl.pmul (mu_ctrl i)
  unfold extra
  simp only [div_eq_mul_inv]
  exact ((hu.psub hv).pmul fInv_ctrl).pmono (by decide)

theorem drive_ctrl (i : Bool) : Ctrl (drive i) (10^2350) := by
  have he := (Coeff.eps_ctrl.pack 0 (by norm_num)).pmul (extra_ctrl i)
  have hm := (Coeff.gamma.pack 1 (by norm_num)).pmul ((mu_ctrl i).padd he)
  exact (hm.psub (move_ctrl i)).pmono (by decide)

theorem denom_lower (b : Bool) (t : ℝ) (hh : h ∈ strip) : 1/2 ≤ denom b t h := by
  have hv := perturb (drive_ctrl true) (by decide) b t hh
  unfold denom
  linarith only [(abs_le.mp hv).2]

theorem denom_pos (t : ℝ) (hh : h ∈ strip) : 0 < denom true t h :=
  lt_of_lt_of_le (by norm_num) (denom_lower true t hh)

theorem denom_ctrl : Ctrl denom (10^2360) := by
  have h₁ := Coeff.one.pack 0 (by norm_num)
  have h₂ := Coeff.eps_ctrl.pack 0 (by norm_num)
  exact (h₁.psub (h₂.pmul (drive_ctrl true))).pmono (by decide)

theorem D_ctrl : Ctrl D (10^7200) := by
  have hi := denom_ctrl.pinv (k:=2) (l:=3) (by norm_num)
    (fun b t _ hh => denom_lower b t hh) (by norm_num)
  unfold D
  simp only [div_eq_mul_inv]
  exact ((drive_ctrl false).pmul hi).pmono (by decide)

theorem D_bounds : Scalar.Bounds D := (D_ctrl.toG (by decide)).G_bounds

end
end Full77
