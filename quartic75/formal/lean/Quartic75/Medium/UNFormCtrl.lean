import Quartic75.Medium.UNForm
import Quartic75.Medium.UNCtrl

/-! # Uniform first derivative estimates for the regular forms above the cut -/

namespace Mid75.Upper
open Quartic75
noncomputable section
set_option autoImplicit false

namespace Form

private theorem sq {f : Bool → ℝ → ℝ → ℝ} {C : ℝ} (h : Ctrl f C) :
    Ctrl (fun b x t => f b x t ^ 2) (4*C*C) := by
  simpa only [pow_two] using h.mul h

private theorem pow_next {f : Bool → ℝ → ℝ → ℝ} {C D : ℝ} {m : ℕ}
    (h : Ctrl f C) (g : Ctrl (fun b x t => f b x t ^ m) D) :
    Ctrl (fun b x t => f b x t ^ (m+1)) (4*D*C) := by
  simpa only [pow_succ] using g.mul h

private theorem frac {f g : Bool → ℝ → ℝ → ℝ} {C D : ℝ}
    (h : Ctrl f C) (k : Ctrl (fun b x t => (g b x t)⁻¹) D) :
    Ctrl (fun b x t => f b x t / g b x t) (4*C*D) := by
  simpa only [div_eq_mul_inv] using h.mul k

private theorem ep_ctrl : Ctrl (fun b _ _ => ep b) 1 :=
  Ctrl.ep.mono (tiny_small.trans (by norm_num))

private theorem one_ctrl : Ctrl (fun _ _ _ => 1) 1 := Ctrl.const (by norm_num)
private theorem neg_two_ctrl : Ctrl (fun _ _ _ => -2) 2 := Ctrl.const (by norm_num)

theorem x_ctrl : Ctrl (fun _ X t => (point X t).1) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_const.add contDiffAt_fst,
    ⟨by norm_num, fun _ _ _ h => x_size h, ?_⟩, ?_, ?_⟩
  · intro _ _ x t z u _ _
    change |xi+x-(xi+z)| ≤ _
    rw [add_sub_add_left_eq_sub]
    linarith only [tiny_pos,abs_nonneg (t-u)]
  · exact (Val.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d1,point])
  · exact (Val.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d2,point])

theorem y_ctrl : Ctrl (fun _ X t => (point X t).2) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_const.add contDiffAt_snd,
    ⟨by norm_num, fun _ _ _ h => y_size h, ?_⟩, ?_, ?_⟩
  · intro _ _ x t z u _ _
    change |-(Data.d:ℝ)+t-(-(Data.d:ℝ)+u)| ≤ _
    rw [add_sub_add_left_eq_sub]
    linarith only [tiny_pos,abs_nonneg (x-z)]
  · exact (Val.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d1,point])
  · exact (Val.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d2,point])

theorem u_ctrl : Ctrl (fun _ => Geom.u) 8 :=
  (((Ctrl.const Mid75.Geom.cc).mul x_ctrl).sub
    ((Ctrl.const Mid75.Geom.ec).mul y_ctrl)).mono (by norm_num)

theorem w_ctrl : Ctrl (fun _ => Geom.w) 8 :=
  (((Ctrl.const Mid75.Geom.ec).mul x_ctrl).add
    ((Ctrl.const Mid75.Geom.cc).mul y_ctrl)).mono (by norm_num)

theorem Z_ctrl : Ctrl (fun _ => Geom.Z) (10^3) :=
  ((one_ctrl.sub (sq u_ctrl)).sub (sq w_ctrl)).mono (by norm_num)

theorem K_ctrl : Ctrl (fun _ X t => Aux.K (Geom.u X t) (Geom.w X t)) (10^5) :=
  ((one_ctrl.sub ((Ctrl.const Mid75.Geom.pc).mul (sq u_ctrl))).sub
    ((Ctrl.const Mid75.Geom.qc).mul (sq w_ctrl))).mono (by norm_num)

theorem L_ctrl : Ctrl Geom.L (10^6) := by
  have hs := ((Ctrl.const Mid75.Geom.uU).mul u_ctrl).add ((Ctrl.const Mid75.Geom.uW).mul w_ctrl)
  exact (K_ctrl.add (ep_ctrl.mul hs)).mono (by norm_num)

private theorem x3_ctrl : Ctrl (fun _ X t => (point X t).1^3) 16 :=
  (pow_next x_ctrl (sq x_ctrl)).mono (by norm_num)

private theorem x4_ctrl : Ctrl (fun _ X t => (point X t).1^4) 64 :=
  (pow_next x_ctrl x3_ctrl).mono (by norm_num)

theorem T_ctrl : Ctrl (fun _ X t => Aux.T (point X t).1) (10^4) := by
  have h₁ := (Ctrl.const Mid75.Form.t0_size).add ((Ctrl.const Mid75.Form.t1_size).mul x_ctrl)
  have h₃ := h₁.add ((Ctrl.const Mid75.Form.t3_size).mul x3_ctrl)
  exact (h₃.add ((Ctrl.const Mid75.Form.t5_size).mul (pow_next x_ctrl x4_ctrl))).mono (by norm_num)

theorem b_ctrl : Ctrl (fun _ X t => Aux.b (point X t).1) (10^4) :=
  ((Ctrl.const Mid75.Form.t5_size).neg.mul x4_ctrl).mono (by norm_num)

theorem den_ctrl : Ctrl den (10^10) :=
  ((Z_ctrl.mul L_ctrl).sub ((ep_ctrl.mul (Ctrl.const Mid75.Form.gamma_size)).mul T_ctrl)).mono
    (by norm_num)

theorem inv_den_ctrl : Ctrl (fun b X t => (den b X t)⁻¹) (10^26) :=
  (den_ctrl.inv (show (0:ℝ) < 30 by norm_num) den_lower).mono (by norm_num)

theorem inv_Z_ctrl : Ctrl (fun _ X t => (Geom.Z X t)⁻¹) (10^9) :=
  (Z_ctrl.inv (show (0:ℝ) < 2 by norm_num) (fun b _ _ h =>
    le_trans (by norm_num) (Geom.range (b:=b) h).1)).mono (by norm_num)

theorem inv_L_ctrl : Ctrl (fun b X t => (Geom.L b X t)⁻¹) (10^17) :=
  (L_ctrl.inv (show (0:ℝ) < 25 by norm_num) (fun b _ _ h =>
    le_trans (by norm_num) (Geom.range (b:=b) h).2.2.1)).mono (by norm_num)

variable {i j : ℝ}

theorem dQ_ctrl (hi : |i| ≤ 2) (hj : |j| ≤ 2) :
    Ctrl (fun _ X t => Aux.dQ (Geom.u X t) (Geom.w X t) i j) (10^4) :=
  (neg_two_ctrl.mul ((u_ctrl.mul (Ctrl.const hi)).add
    (w_ctrl.mul (Ctrl.const hj)))).mono (by norm_num)

theorem dK_ctrl (hi : |i| ≤ 2) (hj : |j| ≤ 2) :
    Ctrl (fun _ X t => Aux.dK (Geom.u X t) (Geom.w X t) i j) (10^5) := by
  have h₁ := ((Ctrl.const Mid75.Geom.pc).mul u_ctrl).mul (Ctrl.const hi)
  have h₂ := ((Ctrl.const Mid75.Geom.qc).mul w_ctrl).mul (Ctrl.const hj)
  exact (neg_two_ctrl.mul (h₁.add h₂)).mono (by norm_num)

theorem df_ctrl (hi : |i| ≤ 2) (hj : |j| ≤ 2) : Ctrl (df i j) (10^23) := by
  have hs : |Aux.shift i j| ≤ 400 :=
    (Mid75.Geom.plus (Mid75.Geom.prod Mid75.Geom.uU hi) (Mid75.Geom.prod Mid75.Geom.uW hj)).trans (by norm_num)
  have hz := frac (dQ_ctrl hi hj) inv_Z_ctrl
  have hl := frac ((dK_ctrl hi hj).add (ep_ctrl.mul (Ctrl.const hs))) inv_L_ctrl
  exact (hz.add ((Ctrl.const Mid75.Geom.nc).mul hl)).mono (by norm_num)

theorem dfi_ctrl (i : Bool) :
    Ctrl (df (Mid75.Geom.vi i) (Mid75.Geom.vj i)) (10^23) :=
  df_ctrl ((Mid75.Geom.vi_size i).trans (by norm_num)) ((Mid75.Geom.vj_size i).trans (by norm_num))

private theorem A_ctrl {a0 a1 a2 : ℝ} (h₀ : |a0| ≤ 6) (h₁ : |a1| ≤ 6) (h₂ : |a2| ≤ 6) :
    Ctrl (fun _ X t => a0 + a1 * Geom.Z X t + a2 * (Geom.Z X t)^2) (10^8) :=
  (((Ctrl.const h₀).add ((Ctrl.const h₁).mul Z_ctrl)).add
    ((Ctrl.const h₂).mul (sq Z_ctrl))).mono (by norm_num)

theorem omega_ctrl (hi : |i| ≤ 2) (hj : |j| ≤ 2) :
    Ctrl (fun _ X t => Aux.omega (Geom.u X t) (Geom.w X t) i j) (10^12) := by
  have h₀ : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
  have h₁ : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
  have h₂ : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
  have h₃ : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
  have h₄ : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
  have h₅ : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
  have hg : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
  have ha := ((A_ctrl h₀ h₁ h₂).mul (Ctrl.const hj)).sub
    ((A_ctrl h₃ h₄ h₅).mul (Ctrl.const hi))
  have hc := ((Ctrl.const h₂).mul w_ctrl).sub ((Ctrl.const h₅).mul u_ctrl)
  have hh := Ctrl.const (show |(1/2:ℝ)| ≤ 1 by norm_num)
  have hz := ((hh.mul Z_ctrl).mul hc).mul (dQ_ctrl hi hj)
  exact ((ha.sub hz).sub ((Ctrl.const hg).mul (dK_ctrl hi hj))).mono (by norm_num)

theorem correction_ctrl (hi : |i| ≤ 2) (hj : |j| ≤ 2) :
    Ctrl (fun _ X t => Aux.correction (Geom.u X t) (Geom.w X t) i j) (10^13) := by
  have h : |(Data.r0:ℝ)| ≤ 20000 ∧ |(Data.r1:ℝ)| ≤ 20000 ∧ |(Data.r2:ℝ)| ≤ 20000 ∧
      |(Data.s0:ℝ)| ≤ 20000 ∧ |(Data.s1:ℝ)| ≤ 20000 ∧ |(Data.s2:ℝ)| ≤ 20000 := by
    exact_mod_cast Data.correction_sizes
  obtain ⟨r₀,r₁,r₂,s₀,s₁,s₂⟩ := h
  have hr := ((Ctrl.const r₀).add ((Ctrl.const r₁).mul Z_ctrl)).add ((Ctrl.const r₂).mul K_ctrl)
  have hs := ((Ctrl.const s₀).add ((Ctrl.const s₁).mul Z_ctrl)).add ((Ctrl.const s₂).mul K_ctrl)
  exact (((w_ctrl.mul hr).mul (Ctrl.const hi)).add
    ((u_ctrl.mul hs).mul (Ctrl.const hj))).mono (by norm_num)

theorem om_ctrl (hi : |i| ≤ 2) (hj : |j| ≤ 2) : Ctrl (om i j) (10^15) :=
  ((omega_ctrl hi hj).add (ep_ctrl.mul (correction_ctrl hi hj))).mono (by norm_num)

theorem form_ctrl {dx dy : ℝ} (hx : |dx| ≤ 1) (hy : |dy| ≤ 1) :
    Ctrl (form dx dy) (10^55) := by
  have hi : |Aux.U dx dy| ≤ 2 :=
    (Mid75.Geom.minus (Mid75.Geom.prod Mid75.Geom.cc hx) (Mid75.Geom.prod Mid75.Geom.ec hy)).trans (by norm_num)
  have hj : |Aux.W dx dy| ≤ 2 :=
    (Mid75.Geom.plus (Mid75.Geom.prod Mid75.Geom.ec hx) (Mid75.Geom.prod Mid75.Geom.cc hy)).trans (by norm_num)
  have h := ((om_ctrl hi hj).add ((ep_ctrl.mul b_ctrl).mul (Ctrl.const hx))).sub
    (T_ctrl.mul (df_ctrl hi hj))
  exact (frac h inv_den_ctrl).mono (by norm_num)

end Form

theorem P_ctrl_small : Ctrl P (10^55) := by
  have he : P = Form.form 1 0 := by
    funext b X t
    exact (Form.form_eq 1 0 b X t).symm
  rw [he]
  exact Form.form_ctrl (by norm_num) (by norm_num)

theorem V_ctrl_small : Ctrl V (10^55) := by
  have he : V = Form.form 0 1 := by
    funext b X t
    exact (Form.form_eq 0 1 b X t).symm
  rw [he]
  exact Form.form_ctrl (by norm_num) (by norm_num)

theorem P_ctrl : Ctrl P (10^100) := P_ctrl_small.mono (by norm_num)
theorem V_ctrl : Ctrl V (10^100) := V_ctrl_small.mono (by norm_num)

#print axioms P_ctrl
#print axioms V_ctrl

end
end Mid75.Upper
