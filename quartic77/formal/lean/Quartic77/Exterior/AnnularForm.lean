import Quartic77.Exterior.AnnularBasis
import Quartic77.Exterior.AnnularTile
import Quartic77.Flow.Base
import Quartic77.Exterior.AnnularCtrl
import Quartic75.Flow.LMPolarDeriv
import Quartic77.Exterior.AnnularEnergy

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAForm, EAFormAux, EAFormCtrl, EAAngular, EARadialTwin, EACurve. -/

/-! # The regular form on the annular charts -/
namespace Annular77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
export Cap77 (alpha_eq theta_linear psi_linear)

namespace Form
variable (j : Bool)

def Q (v u : ℝ) := Aux.Q (U j v u) (W j v u)
def L (b : Bool) (v u : ℝ) := Aux.K (U j v u) (W j v u) + ep b * Aux.shift (U j v u) (W j v u)
def den (b : Bool) (v u : ℝ) := Q j v u * L j b v u - ep b * (Data.gamma:ℝ) * Aux.T (point j v u).1

def df (i k : ℝ) (b : Bool) (v u : ℝ) :=
  Aux.dQ (U j v u) (W j v u) i k / Q j v u +
    (Data.nu:ℝ) * ((Aux.dK (U j v u) (W j v u) i k + ep b * Aux.shift i k) / L j b v u)

def om (i k : ℝ) (b : Bool) (v u : ℝ) :=
  Aux.omega (U j v u) (W j v u) i k + ep b * Aux.correction (U j v u) (W j v u) i k

def form (dx dy : ℝ) (b : Bool) (v u : ℝ) :=
  (om j (Aux.U dx dy) (Aux.W dx dy) b v u + ep b * Aux.b (point j v u).1 * dx -
    Aux.T (point j v u).1 * df j (Aux.U dx dy) (Aux.W dx dy) b v u) / den j b v u

theorem den_eq (v u : ℝ) : Aux.thetaDen (point j v u).1 (point j v u).2 = den j true v u := by
  rw [Aux.thetaDen,Coords.Uid,Coords.Wid]
  rfl

theorem form_eq (dx dy : ℝ) (b : Bool) (v u : ℝ) :
    form j dx dy b v u = theta b (point j v u).1 (point j v u).2 dx dy := by
  cases b
  · simp only [theta,Bool.false_eq_true,if_false,Coords.Uid,Coords.Wid,
      form,om,df,den,Q,L,ep,zero_mul,add_zero,sub_zero,Quartic77.Fixed.Dyadic.ChordForm.psi,
      Quartic77.Fixed.Dyadic.ChordForm.df,Cap77.Geom.nu_eq]
    ring
  · simp only [theta,if_true,Aux.theta,Aux.dfstar,Coords.Uid,Coords.Wid,den_eq]
    rfl

theorem Q_lower {v u : ℝ} (h : tile j v u) : 1/G ≤ Q j v u := by
  rw [Q,Coords.Qid (tile_strip h)]
  exact (Coords.range (b:=false) h).1

theorem L_lower (b : Bool) {v u : ℝ} (h : tile j v u) : 1/(2*G) ≤ -L j b v u := by
  rw [L,Coords.Kid (tile_strip h)]
  have hk := (Coords.range (b:=b) h).2.1
  unfold K at hk
  linarith only [hk]

theorem x_size {v u : ℝ} (h : tile j v u) : |(point j v u).1| ≤ 1 := by
  have hz : 0 < Chart.Q (point j v u).1 (point j v u).2 := by
    rw [Chart.Q,Coords.Uid,Coords.Wid]
    exact (one_div_pos.mpr G_pos).trans_le (Q_lower j h)
  rw [Chart.Q_formula] at hz
  rw [abs_le]
  constructor <;> nlinarith only [hz,sq_nonneg (point j v u).2]

theorem den_lower (b : Bool) (v u : ℝ) (h : tile j v u) : 1/(4*G^2) ≤ -den j b v u := by
  have hg := G_pos
  have hz := Q_lower j h
  have h₁ := mul_le_mul hz (L_lower j b h) (by positivity) ((one_div_pos.mpr hg).le.trans hz)
  have h₂ := (neg_le_abs _).trans (Cap77.Geom.prod
    (Cap77.Geom.prod (Center77.Geom.ep_tiny b) Cap77.Form.gamma_size) (Cap77.Form.T_size (x_size j h)))
  have ht : tiny*1*24 ≤ 1/(4*G^2) := by
    have hh : G*tiny ≤ 1/G^2 := by
      simpa only [pow_one] using suppressed (m:=1) (n:=2) (by decide)
    have hk : (96:ℝ) ≤ G := le_trans (by norm_num) (G_ge 2 (by decide))
    rw [show 1/(4*G^2) = (1/G^2)/4 by ring]
    linarith only [hh,mul_le_mul_of_nonneg_right hk tiny_pos.le]
  have hi : 1/G * (1/(2*G)) = 2 * (1/(4*G^2)) := by ring
  unfold den
  linarith only [h₁,h₂,ht,hi]

theorem axes (b : Bool) (v u dx dy : ℝ) :
    theta b (xCoord j v u) (yCoord j v u) dx dy =
      form j 1 0 b v u * dx + form j 0 1 b v u * dy := by
  rw [xCoord,yCoord,← form_eq]
  simp only [form,om,df,Aux.U,Aux.W,Aux.omega,Aux.correction,Aux.dQ,Aux.dK,Aux.shift]
  ring

end Form
theorem thetaDen_neg {j : Bool} {v u : ℝ} (ht : tile j v u) :
    Aux.thetaDen (point j v u).1 (point j v u).2 < 0 := by
  rw [Form.den_eq]
  exact neg_pos.mp (lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos G_pos 2)))
    (Form.den_lower j true v u ht))

end
end Annular77

/-! # Uniform first derivative estimates for the regular forms throughout the annular tile -/

namespace Annular77
open Quartic77.Fixed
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
  ((one_ctrl.sub ((Ctrl.const (j:=j) Cap77.Geom.pc).mul (sq h.u))).sub
    ((Ctrl.const (j:=j) Cap77.Geom.qc).mul (sq h.w))).mono (by linarith only [growth])

private theorem L_num_ctrl : Ctrl j (L j) (10000*B0^2) := by
  have hs := ((Ctrl.const (j:=j) Cap77.Geom.uU).mul h.u).add ((Ctrl.const (j:=j) Cap77.Geom.uW).mul h.w)
  exact ((K_ctrl h).add (ep_ctrl.mul hs)).mono (by linarith only [growth])

private theorem x3_ctrl : Ctrl j (fun _ X t => (point j X t).1^3) (16*B0^3) :=
  (pow_next h.x (sq h.x)).mono (by linarith only [growth])

private theorem x4_ctrl : Ctrl j (fun _ X t => (point j X t).1^4) (64*B0^4) :=
  (pow_next h.x (x3_ctrl h)).mono (by linarith only [growth])

private theorem T_ctrl : Ctrl j (fun _ X t => Aux.T (point j X t).1) (B0^6) := by
  have h₁ := (Ctrl.const (j:=j) Cap77.Form.t0_size).add ((Ctrl.const (j:=j) Cap77.Form.t1_size).mul h.x)
  have h₃ := h₁.add ((Ctrl.const (j:=j) Cap77.Form.t3_size).mul (x3_ctrl h))
  exact (h₃.add ((Ctrl.const (j:=j) Cap77.Form.t5_size).mul (pow_next h.x (x4_ctrl h)))).mono (by linarith only [growth])

private theorem b_ctrl : Ctrl j (fun _ X t => Aux.b (point j X t).1) (B0^6) :=
  ((Ctrl.const (j:=j) Cap77.Form.t5_size).neg.mul (x4_ctrl h)).mono (by linarith only [growth])

private theorem den_ctrl : Ctrl j (den j) (B0^7) :=
  (((Z_num_ctrl h).mul (L_num_ctrl h)).sub ((ep_ctrl.mul (Ctrl.const (j:=j) Cap77.Form.gamma_size)).mul (T_ctrl h))).mono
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
  have h₁ := ((Ctrl.const (j:=j) Cap77.Geom.pc).mul h.u).mul (Ctrl.const (j:=j) hi)
  have h₂ := ((Ctrl.const (j:=j) Cap77.Geom.qc).mul h.w).mul (Ctrl.const (j:=j) hk)
  exact (neg_two_ctrl.mul (h₁.add h₂)).mono (by linarith only [growth])

private theorem df_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (df j i k) (G^8) := by
  have hs : |Aux.shift i k| ≤ 400 :=
    (Cap77.Geom.plus (Cap77.Geom.prod Cap77.Geom.uU hi) (Cap77.Geom.prod Cap77.Geom.uW hk)).trans (by norm_num)
  have hz := frac (dQ_ctrl h hi hk) (inv_Z_ctrl h)
  have hl := frac ((dK_ctrl h hi hk).add (ep_ctrl.mul (Ctrl.const (j:=j) hs))) (inv_L_ctrl h)
  refine (hz.add ((Ctrl.const (j:=j) Cap77.Geom.nc).mul hl)).mono ?_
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
    (Cap77.Geom.minus (Cap77.Geom.prod Cap77.Geom.cc hx) (Cap77.Geom.prod Cap77.Geom.ec hy)).trans (by norm_num)
  have hk : |Aux.W dx dy| ≤ 2 :=
    (Cap77.Geom.plus (Cap77.Geom.prod Cap77.Geom.ec hx) (Cap77.Geom.prod Cap77.Geom.cc hy)).trans (by norm_num)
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
end Annular77

/-! # The two annular pullbacks have controlled first derivatives -/
namespace Annular77
noncomputable section
set_option autoImplicit false

private theorem basic (j : Bool) : Form.Basic j :=
  ⟨Coords.U_ctrl0 j,Coords.W_ctrl0 j,Coords.x_ctrl0 j⟩

private theorem control {j : Bool} {f g : ℝ → ℝ → ℝ}
    (h : Ctrl j (fun _ => f) G) (k : Ctrl j (fun _ => g) G) :
    Ctrl j (fun b w u => theta b (xCoord j w u) (yCoord j w u) (f w u) (g w u)) (G^20) := by
  have h₁ := Form.form_ctrl (basic j) (dx:=1) (dy:=0) (by norm_num) (by norm_num)
  have h₂ := Form.form_ctrl (basic j) (dx:=0) (dy:=1) (by norm_num) (by norm_num)
  have he : 4*G^17*G+4*G^17*G ≤ G^20 := by
    calc
      _ = 8*G^18 := by ring
      _ ≤ G^19 := G_step (by linarith only [G_ten]) 18
      _ ≤ _ := G_mono (by decide)
  simp only [Form.axes]
  exact ((h₁.mul h).add (h₂.mul k)).mono he

theorem P_ctrl (j : Bool) : Ctrl j (P j) (G^20) :=
  control (Coords.x_ctrl j).ctrl1 (Coords.y_ctrl j).ctrl1

theorem T_ctrl (j : Bool) : Ctrl j (T j) (G^20) :=
  control (Coords.x_ctrl j).ctrl2 (Coords.y_ctrl j).ctrl2

end
end Annular77

/-! # Estimates using powers of a common lower bound for the reciprocal ellipse distance -/
namespace Annular77
noncomputable section
set_option autoImplicit false

def fine : ℝ := G^30*tiny
def broad : ℝ := G^65*tiny

lemma fine_nonneg : 0 ≤ fine := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le
lemma broad_nonneg : 0 ≤ broad := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le
lemma fine_le_broad : fine ≤ broad := mul_le_mul_of_nonneg_right (G_mono (by decide)) tiny_pos.le
lemma fine_large : G^26*tiny ≤ fine := mul_le_mul_of_nonneg_right (G_mono (by decide)) tiny_pos.le
lemma tiny_fine : tiny ≤ fine := le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one)

variable {j : Bool} {f : FN} {u v : FN₁} {x y e E C D a₀ b₀ : ℝ}

theorem Ctrl.curve (h : Ctrl j f C)
    (hu : Twin e a₀ u x y) (hv : Twin e b₀ v x y)
    (he : 0 ≤ e) (heE : e ≤ E) (hclose : tiny+(a₀+b₀)*e ≤ E)
    (ht : tile j (u true x) (v true x)) (ht' : tile j (u false y) (v false y)) :
    Twin E (C + 2*C*(a₀+b₀)) (fun b z => f b (u b z) (v b z)) x y := by
  have he' : 0 ≤ E := he.trans heE
  have h₁ := h.val.nonneg
  have h₂ := hu.val.nonneg
  have h₃ := hv.val.nonneg
  have hc : tiny+|u true x - u false y|+|v true x - v false y| ≤ E := by
    linarith only [hu.val.close,hv.val.close,hclose]
  have hd := Cap75.along ((h.smooth true _ _ ht).differentiableAt (by norm_num))
    hu.left.hasDerivAt hv.left.hasDerivAt
  have hd' := Cap75.along ((h.smooth false _ _ ht').differentiableAt (by norm_num))
    hu.right.hasDerivAt hv.right.hasDerivAt
  refine Cap75.Twin.of_der hd hd' ?_ ?_
  · exact ((h.val.pair true false ht ht').enlarge hc).mono he' (le_add_of_nonneg_right (by positivity))
  · have a₁ := (h.fst.pair true false ht ht').enlarge hc
    have b₁ := (h.snd.pair true false ht ht').enlarge hc
    exact ((a₁.mul (hu.der.enlarge heE)).add (b₁.mul (hv.der.enlarge heE))).mono he' (by linarith)

theorem Ctrl.angular (h : Ctrl j f (G^20))
    (hu : Twin (G^26*tiny) (10^2) u x y) (hv : Twin (G^26*tiny) (10^52) v x y)
    (ht : tile j (u true x) (v true x)) (ht' : tile j (u false y) (v false y)) :
    Twin fine (G^21) (fun b z => f b (u b z) (v b z)) x y := by
  have hp := tiny_pos
  have hg := G_pos
  have hh : tiny ≤ G^26*tiny := le_mul_of_one_le_left hp.le (one_le_pow₀ G_one)
  have hi : 10^53*G^26 ≤ G^30 := (G_step (G_ge 53 (by decide)) 26).trans (G_mono (by decide))
  have he : tiny+(10^2+10^52)*(G^26*tiny) ≤ fine := by
    unfold fine
    linarith only [hp, hh, mul_le_mul_of_nonneg_right hi hp.le]
  have ha : 10^53*G^20 ≤ G^21 := G_step (G_ge 53 (by decide)) 20
  exact (h.curve hu hv (by positivity) fine_large he ht ht').mono fine_nonneg
    (by linarith only [h.val.nonneg,ha])

theorem _root_.Cap75.Twin.annul_mul {m n : ℕ}
    (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(m+n+1)) (fun b t => u b t * v b t) x y := by
  apply (h.mul g fine_nonneg).mono fine_nonneg
  rw [mul_assoc,← pow_add]
  exact G_step (le_trans (by norm_num) G_ten) _

private theorem powMax (m n : ℕ) : G^m + G^n ≤ G^(max m n + 1) := by
  calc
    _ ≤ 2*G^(max m n) := by
      rw [two_mul]; exact add_le_add (G_mono (le_max_left _ _)) (G_mono (le_max_right _ _))
    _ ≤ _ := G_step (le_trans (by norm_num) G_ten) _

theorem _root_.Cap75.Twin.annul_add {m n : ℕ} (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(max m n+1)) (fun b t => u b t + v b t) x y :=
  (h.add g).mono fine_nonneg (powMax m n)
theorem _root_.Cap75.Twin.annul_sub {m n : ℕ} (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(max m n+1)) (fun b t => u b t - v b t) x y :=
  (h.sub g).mono fine_nonneg (powMax m n)

theorem inverse_pair {z w : ℝ} (h : PairBound fine (G^29) z w)
    (hz : 1/10^8 ≤ z) (hw : 1/10^8 ≤ w) :
    PairBound broad (10^8) z⁻¹ w⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := h.inv_bounds (by positivity) hz hw
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  have hi : 10^8*G^59 ≤ G^65 := (G_step (G_ge 8 (by decide)) 59).trans (G_mono (by decide))
  unfold fine broad
  calc
    _ = 10^8*(10^8*G^59)*tiny := by ring
    _ ≤ 10^8*G^65*tiny := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by positivity)) tiny_pos.le
    _ = _ := by ring

end
end Annular77

/-! # Comparing the angular coordinates at two nearby radii -/
namespace Annular77
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "δ" => G^26*tiny
private theorem he : 0 ≤ δ := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le

namespace Radial
variable {x y s : ℝ}

theorem rate_bound {f : Bool → ℝ} (hq : Ctrl false (fun b _ _ => f b) tiny) :
    Twin δ 1 (fun b _ => f b) x y := by
  have ht := tile_base false
  have h : PairBound tiny tiny (f true) (f false) := by
    simpa only [sub_self,abs_zero,add_zero] using hq.val.pair true false ht ht
  apply Cap75.Twin.constant he
  exact (h.enlarge (le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one))).mono he
    (tiny_small.trans (by norm_num))

structure Pieces (s x y : ℝ) : Prop where
  v : Twin δ (10^2) (fun _ r => V s r) x y
  v' : Twin δ 1 (fun _ _ => -cos s) x y
  vs : Twin δ (10^3) (fun _ r => r*sin s) x y
  y' : Twin δ 1 (fun _ _ => sin s) x y
  ys : Twin δ (10^3) (fun _ r => r*cos s) x y
  fold : Fan.Parts δ (sin s) x y

theorem pieces (hx : |x| ≤ 19) (hy : |y| ≤ 19) (hxy : |x-y| ≤ δ) : Pieces s x y := by
  have hu := abs_sin_le_one s
  have hv := abs_cos_le_one s
  have hn : |-cos s| ≤ 1 := by rwa [abs_neg]
  have hr := coord_twin (v:=0) (by norm_num : |(1:ℝ)| ≤ 1) (by norm_num) hx hy hxy
  simp only [mul_one,zero_add] at hr
  have hs := Cap75.Twin.const (x:=x) (y:=y) he hu
  have hc := Cap75.Twin.const (x:=x) (y:=y) he hv
  refine ⟨?_,hc.neg,(hr.mul hs he).mono he (by norm_num),hs,(hr.mul hc he).mono he (by norm_num),
    Fan.parts hu hx hy hxy (le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one))⟩
  simpa only [V,sub_eq_add_neg,mul_neg] using coord_twin (v:=w0) hn (by norm_num [w0]) hx hy hxy

namespace Pieces
variable (h : Pieces s x y)
include h

theorem coord (j : Bool) : Twin δ (10^52) (fun b r => X j b s r) x y :=
  h.fold.coord.mono he (by norm_num)
theorem dep : Twin δ (10^52) (fun b r => depthY b (Y s r)) x y :=
  h.fold.wall.mono he (by norm_num)
theorem xr (j : Bool) : Twin δ (10^52) (fun b r => Xr j b s r) x y :=
  (h.fold.slope.mul h.y' he).mono he (by norm_num)
theorem xs (j : Bool) : Twin δ (10^52) (fun b r => Xs j b s r) x y :=
  (h.fold.slope.mul h.ys he).mono he (by norm_num)
end Pieces
end Radial
end
end Annular77

/-! # Angular and radial components along two neighboring annular rays -/
namespace Annular77
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "δ" => G^26*tiny

def ar (j b : Bool) (s r : ℝ) :=
  d1 (B j b) (V s r) (X j b s r)*(-cos s) +
  d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY b (Y s r)*sin s

def az (j b : Bool) (s r : ℝ) :=
  d1 (B j b) (V s r) (X j b s r)*(r*sin s) +
  d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY b (Y s r)*(r*cos s)

structure Components (j : Bool) (s x y : ℝ) : Prop where
  ar' : Twin fine (G^27) (fun b => ar j b s) x y
  az' : Twin fine (G^27) (fun b => az j b s) x y
  pr : Twin fine (G^27) (fun b => rad j b s) x y
  wz : Twin fine (G^27) (fun b => ang j b s) x y

variable {x y s : ℝ} {j : Bool}

private theorem grow {f : FN₁} {a : ℝ} (h : Twin δ a f x y) (ha : a ≤ 10^52) :
    Twin fine (G^1) f x y :=
  (h.enlarge fine_large).mono fine_nonneg (by rw [pow_one];exact ha.trans (G_ge 52 (by decide)))

private theorem dot {p q u v : FN₁}
    (hp : Twin fine (G^21) p x y) (hq : Twin fine (G^21) q x y)
    (hu : Twin fine (G^1) u x y) (hv : Twin fine (G^1) v x y) :
    Twin fine (G^24) (fun b t => p b t*u b t+q b t*v b t) x y :=
  (hp.annul_mul hu).annul_add (hq.annul_mul hv)

theorem components (g : Radial.Pieces s x y)
    (ht : tile j (V s x) (X j true s x)) (ht' : tile j (V s y) (X j false s y)) :
    Components j s x y := by
  have bx := (Energy.ctrl1 j).angular g.v (g.coord j) ht ht'
  have bu := (Energy.ctrl2 j).angular g.v (g.coord j) ht ht'
  have formV := (P_ctrl j).angular g.v (g.coord j) ht ht'
  have formU := (T_ctrl j).angular g.v (g.coord j) ht ht'
  have vr := grow g.v' (by norm_num)
  have va := grow g.vs (by norm_num)
  have xr := grow (g.xr j) le_rfl
  have xa := grow (g.xs j) le_rfl
  have dr := grow g.dep le_rfl
  have yr := grow g.y' (by norm_num)
  have ya := grow g.ys (by norm_num)
  exact ⟨((dot bx bu vr xr).annul_add (dr.annul_mul yr)).mono fine_nonneg (G_mono (by decide)),
    ((dot bx bu va xa).annul_add (dr.annul_mul ya)).mono fine_nonneg (G_mono (by decide)),
    (dot formV formU vr xr).mono fine_nonneg (G_mono (by decide)),
    (dot formV formU va xa).mono fine_nonneg (G_mono (by decide))⟩

theorem rate_bound : Twin fine (G^0) (fun b _ => rate b) x y := by
  rw [pow_zero]
  exact (Radial.rate_bound Ctrl.rate).enlarge fine_large

end
end Annular77
