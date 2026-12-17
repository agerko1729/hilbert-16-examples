import Quartic75.Center.CCForm
import Quartic75.Center.CCCtrl

/-! # Uniform first derivative estimates for the regular forms throughout the central tile -/

namespace Center75
open Quartic75
noncomputable section
set_option autoImplicit false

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

theorem x_ctrl : Ctrl j (fun _ X t => (point j X t).1) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_const.add contDiffAt_fst,
    ⟨by norm_num, fun _ _ _ h => x_size j h, ?_⟩, ?_, ?_⟩
  · intro _ _ x t z u _ _
    change |xi+x-(xi+z)| ≤ _
    rw [add_sub_add_left_eq_sub]
    linarith only [tiny_pos,abs_nonneg (t-u)]
  · exact (Val.const (j:=j) (show |(1:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d1,point])
  · exact (Val.const (j:=j) (show |(0:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d2,point])

theorem y_ctrl : Ctrl j (fun _ X t => (point j X t).2) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd),
    ⟨by norm_num, fun _ _ _ h => y_size j h, ?_⟩, ?_, ?_⟩
  · intro _ _ x t z u _ _
    change |-(Data.d:ℝ)+sgn j*t-(-(Data.d:ℝ)+sgn j*u)| ≤ _
    rw [add_sub_add_left_eq_sub,← mul_sub]
    have h := Cap75.Geom.prod (sgn_size j) (le_refl |t-u|)
    linarith only [h,tiny_pos,abs_nonneg (x-z)]
  · exact (Val.const (j:=j) (show |(0:ℝ)| ≤ 1 by norm_num)).congr (by intros; simp [d1,point])
  · apply (Val.const (j:=j) (sgn_size j)).congr
    intro b X t ht
    change sgn j = deriv (fun s => -(Data.d:ℝ) + sgn j * s) t
    simp

theorem u_ctrl : Ctrl j (fun _ => Geom.u j) 8 :=
  (((Ctrl.const (j:=j) Cap75.Geom.cc).mul x_ctrl).sub
    ((Ctrl.const (j:=j) Cap75.Geom.ec).mul y_ctrl)).mono (by norm_num)

theorem w_ctrl : Ctrl j (fun _ => Geom.w j) 8 :=
  (((Ctrl.const (j:=j) Cap75.Geom.ec).mul x_ctrl).add
    ((Ctrl.const (j:=j) Cap75.Geom.cc).mul y_ctrl)).mono (by norm_num)

theorem Z_num_ctrl : Ctrl j (fun _ => Geom.Z j) (10^3) :=
  ((one_ctrl.sub (sq u_ctrl)).sub (sq w_ctrl)).mono (by norm_num)

theorem K_ctrl : Ctrl j (fun _ X t => Aux.K (Geom.u j X t) (Geom.w j X t)) (10^5) :=
  ((one_ctrl.sub ((Ctrl.const (j:=j) Cap75.Geom.pc).mul (sq u_ctrl))).sub
    ((Ctrl.const (j:=j) Cap75.Geom.qc).mul (sq w_ctrl))).mono (by norm_num)

theorem L_num_ctrl : Ctrl j (Geom.L j) (10^6) := by
  have hs := ((Ctrl.const (j:=j) Cap75.Geom.uU).mul u_ctrl).add ((Ctrl.const (j:=j) Cap75.Geom.uW).mul w_ctrl)
  exact (K_ctrl.add (ep_ctrl.mul hs)).mono (by norm_num)

private theorem x3_ctrl : Ctrl j (fun _ X t => (point j X t).1^3) 16 :=
  (pow_next x_ctrl (sq x_ctrl)).mono (by norm_num)

private theorem x4_ctrl : Ctrl j (fun _ X t => (point j X t).1^4) 64 :=
  (pow_next x_ctrl x3_ctrl).mono (by norm_num)

theorem T_ctrl : Ctrl j (fun _ X t => Aux.T (point j X t).1) (10^4) := by
  have h₁ := (Ctrl.const (j:=j) Cap75.Form.t0_size).add ((Ctrl.const (j:=j) Cap75.Form.t1_size).mul x_ctrl)
  have h₃ := h₁.add ((Ctrl.const (j:=j) Cap75.Form.t3_size).mul x3_ctrl)
  exact (h₃.add ((Ctrl.const (j:=j) Cap75.Form.t5_size).mul (pow_next x_ctrl x4_ctrl))).mono (by norm_num)

theorem b_ctrl : Ctrl j (fun _ X t => Aux.b (point j X t).1) (10^4) :=
  ((Ctrl.const (j:=j) Cap75.Form.t5_size).neg.mul x4_ctrl).mono (by norm_num)

theorem den_ctrl : Ctrl j (den j) (10^10) :=
  ((Z_num_ctrl.mul L_num_ctrl).sub ((ep_ctrl.mul (Ctrl.const (j:=j) Cap75.Form.gamma_size)).mul T_ctrl)).mono
    (by norm_num)

theorem Z_ctrl (j : Bool) : Ctrl j (fun _ => Geom.Z j) (G^1) :=
  Z_num_ctrl.mono (by rw [pow_one]; exact G_ge 3 (by decide))

theorem L_ctrl (j : Bool) : Ctrl j (Geom.L j) (G^1) :=
  L_num_ctrl.mono (by rw [pow_one]; exact G_ge 6 (by decide))

/-- All three denominators have absolute bounds independent of G,
    and a lower bound of order 1/G. A single power of G absorbs
    the numerical factor in the reciprocal estimate. -/
private theorem inv_est {f : FN} (hf : Ctrl j f (10^10))
    (hl : ∀ b X t, tile j X t → 1/(400*G) ≤ f b X t) :
    Ctrl j (fun b X t => (f b X t)⁻¹) (G^4) := by
  have hg := G_pos
  refine (hf.inv (show 0 < 400*G by positivity) hl).mono ?_
  calc
    _ ≤ 4 * (401*G)^3 * (10^10+1)^2 := by gcongr; linarith only [G_one]
    _ = (4*401^3*(10^10+1)^2) * G^3 := by ring
    _ ≤ G^4 := G_step (le_trans (by norm_num) (G_ge 30 (by decide))) 3

theorem inv_den_ctrl : Ctrl j (fun b X t => (den j b X t)⁻¹) (G^4) :=
  inv_est den_ctrl (den_lower j)

theorem inv_Z_ctrl : Ctrl j (fun _ X t => (Geom.Z j X t)⁻¹) (G^4) :=
  inv_est (Z_num_ctrl.mono (by norm_num)) (fun b _ _ h =>
    (one_div_le_one_div_of_le (by norm_num) (show 100 ≤ 400*G by linarith only [G_one])).trans
      (Geom.range (b:=b) h).1)

theorem inv_L_ctrl : Ctrl j (fun b X t => (Geom.L j b X t)⁻¹) (G^4) :=
  inv_est (L_num_ctrl.mono (by norm_num)) (fun b _ _ h =>
    (one_div_le_one_div_of_le (mul_pos (by norm_num) G_pos)
      (show 2*G ≤ 400*G by linarith only [G_pos])).trans (Geom.range (b:=b) h).2.2.1)

variable {i k : ℝ}

theorem dQ_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.dQ (Geom.u j X t) (Geom.w j X t) i k) (10^4) :=
  (neg_two_ctrl.mul ((u_ctrl.mul (Ctrl.const (j:=j) hi)).add
    (w_ctrl.mul (Ctrl.const (j:=j) hk)))).mono (by norm_num)

theorem dK_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.dK (Geom.u j X t) (Geom.w j X t) i k) (10^5) := by
  have h₁ := ((Ctrl.const (j:=j) Cap75.Geom.pc).mul u_ctrl).mul (Ctrl.const (j:=j) hi)
  have h₂ := ((Ctrl.const (j:=j) Cap75.Geom.qc).mul w_ctrl).mul (Ctrl.const (j:=j) hk)
  exact (neg_two_ctrl.mul (h₁.add h₂)).mono (by norm_num)

theorem df_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (df j i k) (G^5) := by
  have hs : |Aux.shift i k| ≤ 400 :=
    (Cap75.Geom.plus (Cap75.Geom.prod Cap75.Geom.uU hi) (Cap75.Geom.prod Cap75.Geom.uW hk)).trans (by norm_num)
  have hz := frac (dQ_ctrl (j:=j) hi hk) inv_Z_ctrl
  have hl := frac ((dK_ctrl hi hk).add (ep_ctrl.mul (Ctrl.const (j:=j) hs))) inv_L_ctrl
  refine (hz.add ((Ctrl.const (j:=j) Cap75.Geom.nc).mul hl)).mono ?_
  calc
    _ ≤ 10^7 * G^4 := by linarith only [pow_nonneg G_pos.le 4]
    _ ≤ _ := G_step (G_ge 7 (by decide)) 4

theorem dfi_ctrl (j i : Bool) :
    Ctrl j (df j (Cap75.Geom.vi i) (Cap75.Geom.vj i)) (G^10) :=
  (df_ctrl ((Cap75.Geom.vi_size i).trans (by norm_num))
    ((Cap75.Geom.vj_size i).trans (by norm_num))).mono (G_mono (by decide))

private theorem A_ctrl {a0 a1 a2 : ℝ} (h₀ : |a0| ≤ 6) (h₁ : |a1| ≤ 6) (h₂ : |a2| ≤ 6) :
    Ctrl j (fun _ X t => a0 + a1 * Geom.Z j X t + a2 * (Geom.Z j X t)^2) (10^8) :=
  (((Ctrl.const (j:=j) h₀).add ((Ctrl.const (j:=j) h₁).mul Z_num_ctrl)).add
    ((Ctrl.const (j:=j) h₂).mul (sq Z_num_ctrl))).mono (by norm_num)

theorem omega_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.omega (Geom.u j X t) (Geom.w j X t) i k) (10^12) := by
  have h₀ : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
  have h₁ : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
  have h₂ : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
  have h₃ : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
  have h₄ : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
  have h₅ : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size
  have hg : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
  have ha := ((A_ctrl h₀ h₁ h₂).mul (Ctrl.const (j:=j) hk)).sub
    ((A_ctrl h₃ h₄ h₅).mul (Ctrl.const (j:=j) hi))
  have hc := ((Ctrl.const (j:=j) h₂).mul w_ctrl).sub ((Ctrl.const (j:=j) h₅).mul u_ctrl)
  have hh := Ctrl.const (j:=j) (show |(1/2:ℝ)| ≤ 1 by norm_num)
  have hz := ((hh.mul Z_num_ctrl).mul hc).mul (dQ_ctrl hi hk)
  exact ((ha.sub hz).sub ((Ctrl.const (j:=j) hg).mul (dK_ctrl hi hk))).mono (by norm_num)

theorem correction_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) :
    Ctrl j (fun _ X t => Aux.correction (Geom.u j X t) (Geom.w j X t) i k) (10^13) := by
  have h : |(Data.r0:ℝ)| ≤ 20000 ∧ |(Data.r1:ℝ)| ≤ 20000 ∧ |(Data.r2:ℝ)| ≤ 20000 ∧
      |(Data.s0:ℝ)| ≤ 20000 ∧ |(Data.s1:ℝ)| ≤ 20000 ∧ |(Data.s2:ℝ)| ≤ 20000 := by
    exact_mod_cast Data.correction_sizes
  obtain ⟨r₀,r₁,r₂,s₀,s₁,s₂⟩ := h
  have hr := ((Ctrl.const (j:=j) r₀).add ((Ctrl.const (j:=j) r₁).mul Z_num_ctrl)).add ((Ctrl.const (j:=j) r₂).mul K_ctrl)
  have hs := ((Ctrl.const (j:=j) s₀).add ((Ctrl.const (j:=j) s₁).mul Z_num_ctrl)).add ((Ctrl.const (j:=j) s₂).mul K_ctrl)
  exact (((w_ctrl.mul hr).mul (Ctrl.const (j:=j) hi)).add
    ((u_ctrl.mul hs).mul (Ctrl.const (j:=j) hk))).mono (by norm_num)

theorem om_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (om j i k) (10^15) :=
  ((omega_ctrl hi hk).add (ep_ctrl.mul (correction_ctrl hi hk))).mono (by norm_num)

theorem form_ctrl {dx dy : ℝ} (hx : |dx| ≤ 1) (hy : |dy| ≤ 1) :
    Ctrl j (form j dx dy) (G^11) := by
  have hi : |Aux.U dx dy| ≤ 2 :=
    (Cap75.Geom.minus (Cap75.Geom.prod Cap75.Geom.cc hx) (Cap75.Geom.prod Cap75.Geom.ec hy)).trans (by norm_num)
  have hk : |Aux.W dx dy| ≤ 2 :=
    (Cap75.Geom.plus (Cap75.Geom.prod Cap75.Geom.ec hx) (Cap75.Geom.prod Cap75.Geom.cc hy)).trans (by norm_num)
  have h := ((om_ctrl hi hk).add ((ep_ctrl.mul b_ctrl).mul (Ctrl.const (j:=j) hx))).sub
    (T_ctrl.mul (df_ctrl hi hk))
  have n : 10^15 + 4*(4*1*10^4)*1 + 4*10^4*G^5 ≤ G^6 := by
    calc
      _ ≤ 10^16 * G^5 := by linarith only [one_le_pow₀ G_one (n:=5)]
      _ ≤ _ := G_step (G_ge 16 (by decide)) 5
  refine (frac (h.mono n) inv_den_ctrl).mono ?_
  rw [mul_assoc,← pow_add]
  exact G_step (le_trans (by norm_num) G_ten) 10

end Form

theorem P_ctrl (j : Bool) : Ctrl j (P j) (G^16) := by
  have he : P j = Form.form j 1 0 := by
    funext b X t
    exact (Form.form_eq j 1 0 b X t).symm
  rw [he]
  exact (Form.form_ctrl (by norm_num) (by norm_num)).mono (G_mono (by decide))

theorem V_ctrl (j : Bool) : Ctrl j (V j) (G^16) := by
  have he : V j = Form.form j 0 (sgn j) := by
    funext b X t
    exact (Form.form_eq j 0 (sgn j) b X t).symm
  rw [he]
  exact (Form.form_ctrl (by norm_num) (Form.sgn_size j)).mono (G_mono (by decide))

#print axioms P_ctrl
#print axioms V_ctrl

end
end Center75
