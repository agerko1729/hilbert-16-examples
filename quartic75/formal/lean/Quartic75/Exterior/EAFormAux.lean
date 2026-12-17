import Quartic75.Exterior.EAForm
import Quartic75.Exterior.EACtrl

/-! # Uniform first derivative estimates for the regular forms throughout the annular tile -/

namespace Annular75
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

/-- A common, height-independent cost for the geometric coordinates. -/
def B0 : ℝ := 10^1000

private theorem bound {n : ℕ} (h : n ≤ 20) : B0^n ≤ G := by
  rw [B0,← pow_mul]
  exact G_ge _ (by omega)

private theorem bbig : (10:ℝ)^18 ≤ B0 :=
  pow_le_pow_right₀ (by norm_num) (by decide)

private theorem bone : (1:ℝ) ≤ B0 := le_trans (by norm_num) bbig
private theorem bstep (n : ℕ) : 10^18*B0^n ≤ B0^(n+1) := by
  rw [pow_succ' B0]
  exact mul_le_mul_of_nonneg_right bbig (pow_nonneg (zero_le_one.trans bone) _)

private theorem boost1 : 10^18*B0^1 ≤ B0^2 := bstep 1
private theorem boost6 : 10^18*B0^6 ≤ B0^7 := bstep 6
private theorem boost7 : 10^18*B0^7 ≤ B0^8 := bstep 7
private theorem boost14 : 10^18*B0^14 ≤ B0^15 := bstep 14

private theorem growth :
    10^18 ≤ B0 ∧ 10^18*B0^1 ≤ B0^2 ∧ 10^18*B0^2 ≤ B0^3 ∧
    10^18*B0^3 ≤ B0^4 ∧ 10^18*B0^4 ≤ B0^5 ∧ 10^18*B0^5 ≤ B0^6 ∧ 10^18*B0^6 ≤ B0^7 :=
  ⟨bbig,boost1,bstep 2,bstep 3,bstep 4,bstep 5,boost6⟩

private theorem inv_est {f : FN} (hf : Ctrl j f (B0^7))
    (hl : ∀ b X t, tile j X t → 1/(4*G^2) ≤ f b X t) :
    Ctrl j (fun b X t => (f b X t)⁻¹) (G^7) := by
  have hg := G_pos
  have hu : 1 ≤ B0^7 := one_le_pow₀ bone
  refine (hf.inv (show 0 < 4*G^2 by positivity) hl).mono ?_
  calc
    _ ≤ 4 * (5*G^2)^3 * (2*B0^7)^2 := by
      have hv : 1 ≤ G^2 := one_le_pow₀ G_one
      have hp := pow_le_pow_left₀ (show 0 ≤ 4*G^2+1 by linarith only [hv])
        (show 4*G^2+1 ≤ 5*G^2 by linarith only [hv]) 3
      have hq := pow_le_pow_left₀ (show 0 ≤ B0^7+1 by linarith only [hu])
        (show B0^7+1 ≤ 2*B0^7 by linarith only [hu]) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hq (sq_nonneg _)
        (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hv]) _))
    _ = (2000*B0^14) * G^6 := by ring
    _ ≤ G^7 := G_step (le_trans (by linarith only [boost14,one_le_pow₀ bone (n:=14)])
      (bound (n:=15) (by decide))) 6

private theorem neg_inv_est {f : FN} (hf : Ctrl j f (B0^7))
    (hl : ∀ b X t, tile j X t → 1/(4*G^2) ≤ -f b X t) :
    Ctrl j (fun b X t => (f b X t)⁻¹) (G^7) := by
  simpa only [inv_neg,neg_neg] using (inv_est hf.neg hl).neg

structure Basic (j : Bool) : Prop where
  u : Ctrl j (fun _ => U j) B0
  w : Ctrl j (fun _ => W j) B0
  x : Ctrl j (fun _ => xCoord j) B0

variable (h : Basic j)
include h

private theorem Z_num_ctrl : Ctrl j (fun _ => Q j) (10*B0^2) :=
  ((one_ctrl.sub (sq h.u)).sub (sq h.w)).mono (by linarith only [growth])

private theorem K_ctrl : Ctrl j (fun _ X t => Aux.K (U j X t) (W j X t)) (1000*B0^2) :=
  ((one_ctrl.sub ((Ctrl.const (j:=j) Cap75.Geom.pc).mul (sq h.u))).sub
    ((Ctrl.const (j:=j) Cap75.Geom.qc).mul (sq h.w))).mono (by linarith only [growth])

private theorem L_num_ctrl : Ctrl j (L j) (10000*B0^2) := by
  have hs := ((Ctrl.const (j:=j) Cap75.Geom.uU).mul h.u).add ((Ctrl.const (j:=j) Cap75.Geom.uW).mul h.w)
  exact ((K_ctrl h).add (ep_ctrl.mul hs)).mono (by linarith only [growth])

private theorem x3_ctrl : Ctrl j (fun _ X t => (point j X t).1^3) (16*B0^3) :=
  (pow_next h.x (sq h.x)).mono (by linarith only [growth])

private theorem x4_ctrl : Ctrl j (fun _ X t => (point j X t).1^4) (64*B0^4) :=
  (pow_next h.x (x3_ctrl h)).mono (by linarith only [growth])

private theorem T_ctrl : Ctrl j (fun _ X t => Aux.T (point j X t).1) (B0^6) := by
  have h₁ := (Ctrl.const (j:=j) Cap75.Form.t0_size).add ((Ctrl.const (j:=j) Cap75.Form.t1_size).mul h.x)
  have h₃ := h₁.add ((Ctrl.const (j:=j) Cap75.Form.t3_size).mul (x3_ctrl h))
  exact (h₃.add ((Ctrl.const (j:=j) Cap75.Form.t5_size).mul (pow_next h.x (x4_ctrl h)))).mono (by linarith only [growth])

private theorem b_ctrl : Ctrl j (fun _ X t => Aux.b (point j X t).1) (B0^6) :=
  ((Ctrl.const (j:=j) Cap75.Form.t5_size).neg.mul (x4_ctrl h)).mono (by linarith only [growth])

private theorem den_ctrl : Ctrl j (den j) (B0^7) :=
  (((Z_num_ctrl h).mul (L_num_ctrl h)).sub ((ep_ctrl.mul (Ctrl.const (j:=j) Cap75.Form.gamma_size)).mul (T_ctrl h))).mono
    (by linarith only [growth])

private theorem inv_den_ctrl : Ctrl j (fun b X t => (den j b X t)⁻¹) (G^7) :=
  neg_inv_est (den_ctrl h) (den_lower j)

private theorem inv_Z_ctrl : Ctrl j (fun _ X t => (Q j X t)⁻¹) (G^7) :=
  inv_est ((Z_num_ctrl h).mono (by linarith only [growth]))
    (fun _ _ _ ht => (one_div_le_one_div_of_le G_pos
      (show G ≤ 4*G^2 by nlinarith only [G_one])).trans (Q_lower j ht))

private theorem inv_L_ctrl : Ctrl j (fun b X t => (L j b X t)⁻¹) (G^7) :=
  neg_inv_est ((L_num_ctrl h).mono (by linarith only [growth]))
    (fun b _ _ ht => (one_div_le_one_div_of_le (mul_pos (by norm_num) G_pos)
      (show 2*G ≤ 4*G^2 by nlinarith only [G_one])).trans (L_lower j b ht))

variable {i k : ℝ}

private theorem dQ_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.dQ (U j X t) (W j X t) i k) (10000*B0) :=
  (neg_two_ctrl.mul ((h.u.mul (Ctrl.const (j:=j) hi)).add
    (h.w.mul (Ctrl.const (j:=j) hk)))).mono (by linarith only [growth])

private theorem dK_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.dK (U j X t) (W j X t) i k) (10000*B0) := by
  have h₁ := ((Ctrl.const (j:=j) Cap75.Geom.pc).mul h.u).mul (Ctrl.const (j:=j) hi)
  have h₂ := ((Ctrl.const (j:=j) Cap75.Geom.qc).mul h.w).mul (Ctrl.const (j:=j) hk)
  exact (neg_two_ctrl.mul (h₁.add h₂)).mono (by linarith only [growth])

private theorem df_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (df j i k) (G^8) := by
  have hs : |Aux.shift i k| ≤ 400 :=
    (Cap75.Geom.plus (Cap75.Geom.prod Cap75.Geom.uU hi) (Cap75.Geom.prod Cap75.Geom.uW hk)).trans (by norm_num)
  have hz := frac (dQ_ctrl h hi hk) (inv_Z_ctrl h)
  have hl := frac ((dK_ctrl h hi hk).add (ep_ctrl.mul (Ctrl.const (j:=j) hs))) (inv_L_ctrl h)
  refine (hz.add ((Ctrl.const (j:=j) Cap75.Geom.nc).mul hl)).mono ?_
  calc
    _ ≤ B0^2 * G^7 := by
      have hG := (pow_nonneg G_pos.le 7)
      linarith only [hG,mul_le_mul_of_nonneg_right bbig hG,mul_le_mul_of_nonneg_right boost1 hG]
    _ ≤ _ := G_step (bound (n:=2) (by decide)) 7

private theorem A_ctrl {a0 a1 a2 : ℝ} (h₀ : |a0| ≤ 6) (h₁ : |a1| ≤ 6) (h₂ : |a2| ≤ 6) :
    Ctrl j (fun _ X t => a0 + a1 * Q j X t + a2 * (Q j X t)^2) (B0^5) :=
  (((Ctrl.const (j:=j) h₀).add ((Ctrl.const (j:=j) h₁).mul (Z_num_ctrl h))).add
    ((Ctrl.const (j:=j) h₂).mul (sq (Z_num_ctrl h)))).mono (by linarith only [growth])

private theorem omega_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.omega (U j X t) (W j X t) i k) (B0^6) := by
  have h₀ : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
  have h₁ : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
  have h₂ : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
  have h₃ : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
  have h₄ : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
  have h₅ : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
  have hg : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
  have ha := ((A_ctrl h h₀ h₁ h₂).mul (Ctrl.const (j:=j) hk)).sub
    ((A_ctrl h h₃ h₄ h₅).mul (Ctrl.const (j:=j) hi))
  have hc := ((Ctrl.const (j:=j) h₂).mul h.w).sub ((Ctrl.const (j:=j) h₅).mul h.u)
  have hh := Ctrl.const (j:=j) (show |(1/2:ℝ)| ≤ 1 by norm_num)
  have hz := ((hh.mul (Z_num_ctrl h)).mul hc).mul (dQ_ctrl h hi hk)
  exact ((ha.sub hz).sub ((Ctrl.const (j:=j) hg).mul (dK_ctrl h hi hk))).mono (by linarith only [growth])

private theorem correction_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.correction (U j X t) (W j X t) i k) (B0^5) := by
  have coeff : |(Data.r0:ℝ)| ≤ 20000 ∧ |(Data.r1:ℝ)| ≤ 20000 ∧ |(Data.r2:ℝ)| ≤ 20000 ∧
      |(Data.s0:ℝ)| ≤ 20000 ∧ |(Data.s1:ℝ)| ≤ 20000 ∧ |(Data.s2:ℝ)| ≤ 20000 := by
    exact_mod_cast Data.correction_sizes
  obtain ⟨r₀,r₁,r₂,s₀,s₁,s₂⟩ := coeff
  have hr := ((Ctrl.const (j:=j) r₀).add ((Ctrl.const (j:=j) r₁).mul (Z_num_ctrl h))).add ((Ctrl.const (j:=j) r₂).mul (K_ctrl h))
  have hs := ((Ctrl.const (j:=j) s₀).add ((Ctrl.const (j:=j) s₁).mul (Z_num_ctrl h))).add ((Ctrl.const (j:=j) s₂).mul (K_ctrl h))
  exact (((h.w.mul hr).mul (Ctrl.const (j:=j) hi)).add
    ((h.u.mul hs).mul (Ctrl.const (j:=j) hk))).mono (by linarith only [growth])

private theorem om_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (om j i k) (B0^7) :=
  ((omega_ctrl h hi hk).add (ep_ctrl.mul (correction_ctrl h hi hk))).mono (by linarith only [growth])

theorem form_ctrl {dx dy : ℝ} (hx : |dx| ≤ 1) (hy : |dy| ≤ 1) :
    Ctrl j (form j dx dy) (G^17) := by
  have hi : |Aux.U dx dy| ≤ 2 :=
    (Cap75.Geom.minus (Cap75.Geom.prod Cap75.Geom.cc hx) (Cap75.Geom.prod Cap75.Geom.ec hy)).trans (by norm_num)
  have hk : |Aux.W dx dy| ≤ 2 :=
    (Cap75.Geom.plus (Cap75.Geom.prod Cap75.Geom.ec hx) (Cap75.Geom.prod Cap75.Geom.cc hy)).trans (by norm_num)
  have hs := ((om_ctrl h hi hk).add ((ep_ctrl.mul (b_ctrl h)).mul (Ctrl.const (j:=j) hx))).sub
    ((T_ctrl h).mul (df_ctrl h hi hk))
  have n : B0^7 + 4*(4*1*B0^6)*1 + 4*B0^6*G^8 ≤ G^9 := by
    calc
      _ ≤ B0^8 * G^8 := by
        have hG : 1 ≤ G^8 := one_le_pow₀ G_one
        have h₁ := mul_le_mul_of_nonneg_left hG (pow_nonneg (zero_le_one.trans bone) 6)
        have h₂ := mul_le_mul_of_nonneg_left hG (pow_nonneg (zero_le_one.trans bone) 7)
        have h₃ := mul_le_mul_of_nonneg_right boost6 (zero_le_one.trans hG)
        have h₄ := mul_le_mul_of_nonneg_right boost7 (zero_le_one.trans hG)
        linarith only [h₁,h₂,h₃,h₄,one_le_pow₀ bone (n:=6)]
      _ ≤ _ := G_step (bound (n:=8) (by decide)) 8
  refine (frac (hs.mono n) (inv_den_ctrl h)).mono ?_
  rw [mul_assoc,← pow_add]
  exact G_step (le_trans (by norm_num) G_ten) 16

end Form

end
end Annular75
