import Quartic75.Exterior.EPForm
import Quartic75.Exterior.EPCtrl

/-! # Uniform first derivative estimates for the regular forms throughout the peak tile -/

namespace Peak75
open Quartic75
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

variable {j : Bool}

namespace Form

private theorem sq {f : Bool → ℝ → ℝ → ℝ} {C : ℝ} (h : Ctrl j f C) :
    Ctrl j (fun b x t => f b x t ^ 2) (4*C*C) := by
  simpa only [pow_two] using h.mul h

private theorem pow_next {f : Bool → ℝ → ℝ → ℝ} {C D : ℝ} {m : ℕ}
    (h : Ctrl j f C) (g : Ctrl j (fun b x t => f b x t ^ m) D) :
    Ctrl j (fun b x t => f b x t ^ (m+1)) (4*D*C) := by
  simpa only [pow_succ] using g.mul h

private theorem frac {f g : Bool → ℝ → ℝ → ℝ} {C D : ℝ}
    (h : Ctrl j f C) (k : Ctrl j (fun b x t => (g b x t)⁻¹) D) :
    Ctrl j (fun b x t => f b x t / g b x t) (4*C*D) := by
  simpa only [div_eq_mul_inv] using h.mul k

private theorem ep_ctrl : Ctrl j (fun b _ _ => ep b) 1 :=
  Ctrl.ep.mono (tiny_small.trans (by norm_num))

private theorem one_ctrl : Ctrl j (fun _ _ _ => 1) 1 := Ctrl.const (j:=j) (by norm_num)
private theorem neg_two_ctrl : Ctrl j (fun _ _ _ => -2) 2 := Ctrl.const (j:=j) (by norm_num)

private def B0 : ℝ := 10^100

private theorem bound {n : ℕ} (h : n ≤ 200) : B0^n ≤ G := by
  rw [B0,← pow_mul]
  exact G_ge _ (by omega)

private theorem inv_est {f : FN} (hf : Ctrl j f (B0^7))
    (hl : ∀ b X t, tile j X t → 1/(400*G) ≤ f b X t) :
    Ctrl j (fun b X t => (f b X t)⁻¹) (G^4) := by
  have hg := G_pos
  refine (hf.inv (show 0 < 400*G by positivity) hl).mono ?_
  calc
    _ ≤ 4 * (401*G)^3 * (B0^7+1)^2 := by gcongr; linarith only [G_one]
    _ = (4*401^3*(B0^7+1)^2) * G^3 := by ring
    _ ≤ G^4 := G_step (le_trans (by norm_num [B0]) (bound (n:=15) (by decide))) 3

private theorem neg_inv_est {f : FN} (hf : Ctrl j f (B0^7))
    (hl : ∀ b X t, tile j X t → 1/(400*G) ≤ -f b X t) :
    Ctrl j (fun b X t => (f b X t)⁻¹) (G^4) := by
  simpa only [inv_neg,neg_neg] using (inv_est hf.neg hl).neg

variable (hw : Ctrl j (fun _ => W j) (10^60))
include hw

private theorem x_ctrl : Ctrl j (fun _ X t => (point j X t).1) B0 :=
  (((Ctrl.const (j:=j) Cap75.Geom.cc).mul Ctrl.u).add
    ((Ctrl.const (j:=j) Cap75.Geom.ec).mul hw)).mono (by norm_num [B0])

private theorem Z_num_ctrl : Ctrl j (fun _ => Q j) (B0^2) :=
  ((one_ctrl.sub (sq Ctrl.u)).sub (sq hw)).mono (by norm_num [B0])

private theorem K_ctrl : Ctrl j (fun _ X t => Aux.K t (W j X t)) (10^150) :=
  ((one_ctrl.sub ((Ctrl.const (j:=j) Cap75.Geom.pc).mul (sq Ctrl.u))).sub
    ((Ctrl.const (j:=j) Cap75.Geom.qc).mul (sq hw))).mono (by norm_num [B0])

private theorem L_num_ctrl : Ctrl j (L j) (B0^2) := by
  have hs := ((Ctrl.const (j:=j) Cap75.Geom.uU).mul Ctrl.u).add ((Ctrl.const (j:=j) Cap75.Geom.uW).mul hw)
  exact ((K_ctrl hw).add (ep_ctrl.mul hs)).mono (by norm_num [B0])

private theorem x3_ctrl : Ctrl j (fun _ X t => (point j X t).1^3) (16*B0^3) :=
  (pow_next (x_ctrl hw) (sq (x_ctrl hw))).mono (by norm_num [B0])

private theorem x4_ctrl : Ctrl j (fun _ X t => (point j X t).1^4) (64*B0^4) :=
  (pow_next (x_ctrl hw) (x3_ctrl hw)).mono (by norm_num [B0])

private theorem T_ctrl : Ctrl j (fun _ X t => Aux.T (point j X t).1) (B0^6) := by
  have h₁ := (Ctrl.const (j:=j) Cap75.Form.t0_size).add ((Ctrl.const (j:=j) Cap75.Form.t1_size).mul (x_ctrl hw))
  have h₃ := h₁.add ((Ctrl.const (j:=j) Cap75.Form.t3_size).mul (x3_ctrl hw))
  exact (h₃.add ((Ctrl.const (j:=j) Cap75.Form.t5_size).mul (pow_next (x_ctrl hw) (x4_ctrl hw)))).mono (by norm_num [B0])

private theorem b_ctrl : Ctrl j (fun _ X t => Aux.b (point j X t).1) (B0^6) :=
  ((Ctrl.const (j:=j) Cap75.Form.t5_size).neg.mul (x4_ctrl hw)).mono (by norm_num [B0])

private theorem den_ctrl : Ctrl j (den j) (B0^7) :=
  (((Z_num_ctrl hw).mul (L_num_ctrl hw)).sub ((ep_ctrl.mul (Ctrl.const (j:=j) Cap75.Form.gamma_size)).mul (T_ctrl hw))).mono
    (by norm_num [B0])

private theorem inv_den_ctrl : Ctrl j (fun b X t => (den j b X t)⁻¹) (G^4) :=
  neg_inv_est (den_ctrl hw) (den_lower j)

private theorem inv_Z_ctrl : Ctrl j (fun _ X t => (Q j X t)⁻¹) (G^4) :=
  inv_est ((Z_num_ctrl hw).mono (by norm_num [B0])) (fun _ _ _ h =>
    (one_div_le_one_div_of_le (by norm_num) (show 100 ≤ 400*G by linarith only [G_one])).trans
      (Q_lower j h))

private theorem inv_L_ctrl : Ctrl j (fun b X t => (L j b X t)⁻¹) (G^4) :=
  neg_inv_est ((L_num_ctrl hw).mono (by norm_num [B0])) (fun b _ _ h =>
    (one_div_le_one_div_of_le (mul_pos (by norm_num) G_pos)
      (show 2*G ≤ 400*G by linarith only [G_pos])).trans (L_lower j b h))

variable {i k : ℝ}

private theorem dQ_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.dQ t (W j X t) i k) B0 :=
  (neg_two_ctrl.mul ((Ctrl.u.mul (Ctrl.const (j:=j) hi)).add
    (hw.mul (Ctrl.const (j:=j) hk)))).mono (by norm_num [B0])

private theorem dK_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.dK t (W j X t) i k) B0 := by
  have h₁ := ((Ctrl.const (j:=j) Cap75.Geom.pc).mul Ctrl.u).mul (Ctrl.const (j:=j) hi)
  have h₂ := ((Ctrl.const (j:=j) Cap75.Geom.qc).mul hw).mul (Ctrl.const (j:=j) hk)
  exact (neg_two_ctrl.mul (h₁.add h₂)).mono (by norm_num [B0])

private theorem df_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (df j i k) (G^5) := by
  have hs : |Aux.shift i k| ≤ 400 :=
    (Cap75.Geom.plus (Cap75.Geom.prod Cap75.Geom.uU hi) (Cap75.Geom.prod Cap75.Geom.uW hk)).trans (by norm_num [B0])
  have hz := frac ((dQ_ctrl hw) hi hk) (inv_Z_ctrl hw)
  have hl := frac (((dK_ctrl hw) hi hk).add (ep_ctrl.mul (Ctrl.const (j:=j) hs))) (inv_L_ctrl hw)
  refine (hz.add ((Ctrl.const (j:=j) Cap75.Geom.nc).mul hl)).mono ?_
  calc
    _ ≤ B0^2 * G^4 := by unfold B0; linarith only [pow_nonneg G_pos.le 4]
    _ ≤ _ := G_step (bound (n:=2) (by decide)) 4

private theorem A_ctrl {a0 a1 a2 : ℝ} (h₀ : |a0| ≤ 6) (h₁ : |a1| ≤ 6) (h₂ : |a2| ≤ 6) :
    Ctrl j (fun _ X t => a0 + a1 * Q j X t + a2 * (Q j X t)^2) (B0^5) :=
  (((Ctrl.const (j:=j) h₀).add ((Ctrl.const (j:=j) h₁).mul (Z_num_ctrl hw))).add
    ((Ctrl.const (j:=j) h₂).mul (sq (Z_num_ctrl hw)))).mono (by norm_num [B0])

private theorem omega_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.omega t (W j X t) i k) (B0^6) := by
  have h₀ : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
  have h₁ : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
  have h₂ : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
  have h₃ : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
  have h₄ : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
  have h₅ : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
  have hg : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
  have ha := (((A_ctrl hw) h₀ h₁ h₂).mul (Ctrl.const (j:=j) hk)).sub
    (((A_ctrl hw) h₃ h₄ h₅).mul (Ctrl.const (j:=j) hi))
  have hc := ((Ctrl.const (j:=j) h₂).mul hw).sub ((Ctrl.const (j:=j) h₅).mul Ctrl.u)
  have hh := Ctrl.const (j:=j) (show |(1/2:ℝ)| ≤ 1 by norm_num [B0])
  have hz := ((hh.mul (Z_num_ctrl hw)).mul hc).mul ((dQ_ctrl hw) hi hk)
  exact ((ha.sub hz).sub ((Ctrl.const (j:=j) hg).mul ((dK_ctrl hw) hi hk))).mono (by norm_num [B0])

private theorem correction_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.correction t (W j X t) i k) (B0^5) := by
  have h : |(Data.r0:ℝ)| ≤ 20000 ∧ |(Data.r1:ℝ)| ≤ 20000 ∧ |(Data.r2:ℝ)| ≤ 20000 ∧
      |(Data.s0:ℝ)| ≤ 20000 ∧ |(Data.s1:ℝ)| ≤ 20000 ∧ |(Data.s2:ℝ)| ≤ 20000 := by
    exact_mod_cast Data.correction_sizes
  obtain ⟨r₀,r₁,r₂,s₀,s₁,s₂⟩ := h
  have hr := ((Ctrl.const (j:=j) r₀).add ((Ctrl.const (j:=j) r₁).mul (Z_num_ctrl hw))).add ((Ctrl.const (j:=j) r₂).mul (K_ctrl hw))
  have hs := ((Ctrl.const (j:=j) s₀).add ((Ctrl.const (j:=j) s₁).mul (Z_num_ctrl hw))).add ((Ctrl.const (j:=j) s₂).mul (K_ctrl hw))
  exact (((hw.mul hr).mul (Ctrl.const (j:=j) hi)).add
    ((Ctrl.u.mul hs).mul (Ctrl.const (j:=j) hk))).mono (by norm_num [B0])

private theorem om_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (om j i k) (B0^7) :=
  (((omega_ctrl hw) hi hk).add (ep_ctrl.mul ((correction_ctrl hw) hi hk))).mono (by norm_num [B0])

theorem form_ctrl {dx dy : ℝ} (hx : |dx| ≤ 1) (hy : |dy| ≤ 1) :
    Ctrl j (form j dx dy) (G^11) := by
  have hi : |Aux.U dx dy| ≤ 2 :=
    (Cap75.Geom.minus (Cap75.Geom.prod Cap75.Geom.cc hx) (Cap75.Geom.prod Cap75.Geom.ec hy)).trans (by norm_num [B0])
  have hk : |Aux.W dx dy| ≤ 2 :=
    (Cap75.Geom.plus (Cap75.Geom.prod Cap75.Geom.ec hx) (Cap75.Geom.prod Cap75.Geom.cc hy)).trans (by norm_num [B0])
  have h := (((om_ctrl hw) hi hk).add ((ep_ctrl.mul (b_ctrl hw)).mul (Ctrl.const (j:=j) hx))).sub
    ((T_ctrl hw).mul ((df_ctrl hw) hi hk))
  have n : B0^7 + 4*(4*1*B0^6)*1 + 4*B0^6*G^5 ≤ G^6 := by
    calc
      _ ≤ B0^8 * G^5 := by unfold B0; linarith only [one_le_pow₀ G_one (n:=5)]
      _ ≤ _ := G_step (bound (n:=8) (by decide)) 5
  refine (frac (h.mono n) (inv_den_ctrl hw)).mono ?_
  rw [mul_assoc,← pow_add]
  exact G_step (le_trans (by norm_num [B0]) G_ten) 10

end Form

end
end Peak75
