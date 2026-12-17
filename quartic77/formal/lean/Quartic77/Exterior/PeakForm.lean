import Quartic77.Exterior.PeakBasis
import Quartic77.Exterior.PeakTile
import Quartic77.Flow.Base
import Quartic77.Exterior.PeakCtrl
import Quartic75.Flow.LMPolarDeriv
import Quartic77.Exterior.PeakEnergy

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPForm, EPFormAux, EPFormCtrl, EPLines, EPAngular, EPRadialTwin, EPCurve. -/

/-! # The regular form on the negative-level peak charts -/
namespace Peak77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
export Cap77 (alpha_eq theta_linear psi_linear)

namespace Form
variable (j : Bool)

def Q (v u : ℝ) := Aux.Q u (W j v u)
def L (b : Bool) (v u : ℝ) := Aux.K u (W j v u) + ep b * Aux.shift u (W j v u)
def den (b : Bool) (v u : ℝ) := Q j v u * L j b v u - ep b * (Data.gamma:ℝ) * Aux.T (point j v u).1

def df (i k : ℝ) (b : Bool) (v u : ℝ) :=
  Aux.dQ u (W j v u) i k / Q j v u +
    (Data.nu:ℝ) * ((Aux.dK u (W j v u) i k + ep b * Aux.shift i k) / L j b v u)

def om (i k : ℝ) (b : Bool) (v u : ℝ) :=
  Aux.omega u (W j v u) i k + ep b * Aux.correction u (W j v u) i k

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

theorem x_size {v u : ℝ} (h : tile j v u) : |(point j v u).1| ≤ 1 := by
  have hz : 40/1000 ≤ Chart.Q (point j v u).1 (point j v u).2 := by
    rw [Chart.Q,Coords.Uid,Coords.Wid,Coords.Qid h]
    exact Coords.Z_lower h
  rw [Chart.Q_formula] at hz
  rw [abs_le]
  constructor <;> nlinarith only [hz,sq_nonneg (point j v u).2]

theorem Q_lower {v u : ℝ} (h : tile j v u) : 1/100 ≤ Q j v u := by
  rw [Q,Coords.Qid h]
  linarith only [Coords.Z_lower h]

theorem L_lower (b : Bool) {v u : ℝ} (h : tile j v u) : 1/(2*G) ≤ -L j b v u := by
  have hh := Coords.perturbation (j:=j) (b:=b) (Coords.v_range h) ((Coords.u_upper h).trans (by norm_num))
  rw [L,Coords.Kid h]
  linarith only [h.2.1,le_of_abs_le hh,show 1/G = 2*(1/(2*G)) by ring]

theorem den_lower (b : Bool) (v u : ℝ) (h : tile j v u) : 1/(400*G) ≤ -den j b v u := by
  have hg := G_pos
  have hz := Q_lower j h
  have h₁ := mul_le_mul hz (L_lower j b h) (by positivity) (show 0 ≤ Q j v u by linarith only [hz])
  have h₂ := (neg_le_abs _).trans (Cap77.Geom.prod
    (Cap77.Geom.prod (Center77.Geom.ep_tiny b) Cap77.Form.gamma_size) (Cap77.Form.T_size (x_size j h)))
  have ht : tiny*1*24 ≤ 1/(400*G) := by
    have hh : G*tiny ≤ 1/G := by
      simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
    have hk : (9600:ℝ) ≤ G := le_trans (by norm_num) (G_ge 4 (by decide))
    rw [show 1/(400*G) = (1/G)/400 by ring]
    linarith only [hh,mul_le_mul_of_nonneg_right hk tiny_pos.le]
  have hi : (1/100:ℝ) * (1/(2*G)) = 2 * (1/(400*G)) := by ring
  unfold den
  linarith only [h₁,h₂,ht,hi]

theorem P_eq (b : Bool) (v u : ℝ) : P j b v u = form j e c b v u * Wv j v u := by
  unfold P
  rw [← form_eq]
  simp only [form,om,df,Aux.U,Aux.W,Aux.omega,Aux.correction,Aux.dQ,Aux.dK,Aux.shift]
  ring

theorem T_eq (b : Bool) (v u : ℝ) :
    T j b v u = form j c (-e) b v u + form j e c b v u * Wu j v u := by
  unfold T
  rw [← form_eq]
  simp only [form,om,df,Aux.U,Aux.W,Aux.omega,Aux.correction,Aux.dQ,Aux.dK,Aux.shift]
  ring
end Form

theorem thetaDen_neg {j : Bool} {v u : ℝ} (ht : tile j v u) :
    Aux.thetaDen (point j v u).1 (point j v u).2 < 0 := by
  rw [Form.den_eq]
  exact neg_pos.mp (lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) G_pos))
    (Form.den_lower j true v u ht))

end
end Peak77

/-! # Uniform first derivative estimates for the regular forms throughout the peak tile -/

namespace Peak77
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
  (((Ctrl.const (j:=j) Cap77.Geom.cc).mul Ctrl.u).add
    ((Ctrl.const (j:=j) Cap77.Geom.ec).mul hw)).mono (by norm_num [B0])

private theorem Z_num_ctrl : Ctrl j (fun _ => Q j) (B0^2) :=
  ((one_ctrl.sub (sq Ctrl.u)).sub (sq hw)).mono (by norm_num [B0])

private theorem K_ctrl : Ctrl j (fun _ X t => Aux.K t (W j X t)) (10^150) :=
  ((one_ctrl.sub ((Ctrl.const (j:=j) Cap77.Geom.pc).mul (sq Ctrl.u))).sub
    ((Ctrl.const (j:=j) Cap77.Geom.qc).mul (sq hw))).mono (by norm_num [B0])

private theorem L_num_ctrl : Ctrl j (L j) (B0^2) := by
  have hs := ((Ctrl.const (j:=j) Cap77.Geom.uU).mul Ctrl.u).add ((Ctrl.const (j:=j) Cap77.Geom.uW).mul hw)
  exact ((K_ctrl hw).add (ep_ctrl.mul hs)).mono (by norm_num [B0])

private theorem x3_ctrl : Ctrl j (fun _ X t => (point j X t).1^3) (16*B0^3) :=
  (pow_next (x_ctrl hw) (sq (x_ctrl hw))).mono (by norm_num [B0])

private theorem x4_ctrl : Ctrl j (fun _ X t => (point j X t).1^4) (64*B0^4) :=
  (pow_next (x_ctrl hw) (x3_ctrl hw)).mono (by norm_num [B0])

private theorem T_ctrl : Ctrl j (fun _ X t => Aux.T (point j X t).1) (B0^6) := by
  have h₁ := (Ctrl.const (j:=j) Cap77.Form.t0_size).add ((Ctrl.const (j:=j) Cap77.Form.t1_size).mul (x_ctrl hw))
  have h₃ := h₁.add ((Ctrl.const (j:=j) Cap77.Form.t3_size).mul (x3_ctrl hw))
  exact (h₃.add ((Ctrl.const (j:=j) Cap77.Form.t5_size).mul (pow_next (x_ctrl hw) (x4_ctrl hw)))).mono (by norm_num [B0])

private theorem b_ctrl : Ctrl j (fun _ X t => Aux.b (point j X t).1) (B0^6) :=
  ((Ctrl.const (j:=j) Cap77.Form.t5_size).neg.mul (x4_ctrl hw)).mono (by norm_num [B0])

private theorem den_ctrl : Ctrl j (den j) (B0^7) :=
  (((Z_num_ctrl hw).mul (L_num_ctrl hw)).sub ((ep_ctrl.mul (Ctrl.const (j:=j) Cap77.Form.gamma_size)).mul (T_ctrl hw))).mono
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
  have h₁ := ((Ctrl.const (j:=j) Cap77.Geom.pc).mul Ctrl.u).mul (Ctrl.const (j:=j) hi)
  have h₂ := ((Ctrl.const (j:=j) Cap77.Geom.qc).mul hw).mul (Ctrl.const (j:=j) hk)
  exact (neg_two_ctrl.mul (h₁.add h₂)).mono (by norm_num [B0])

private theorem df_ctrl (hi : |i| ≤ 2) (hk : |k| ≤ 2) : Ctrl j (df j i k) (G^5) := by
  have hs : |Aux.shift i k| ≤ 400 :=
    (Cap77.Geom.plus (Cap77.Geom.prod Cap77.Geom.uU hi) (Cap77.Geom.prod Cap77.Geom.uW hk)).trans (by norm_num [B0])
  have hz := frac ((dQ_ctrl hw) hi hk) (inv_Z_ctrl hw)
  have hl := frac (((dK_ctrl hw) hi hk).add (ep_ctrl.mul (Ctrl.const (j:=j) hs))) (inv_L_ctrl hw)
  refine (hz.add ((Ctrl.const (j:=j) Cap77.Geom.nc).mul hl)).mono ?_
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
    (Cap77.Geom.minus (Cap77.Geom.prod Cap77.Geom.cc hx) (Cap77.Geom.prod Cap77.Geom.ec hy)).trans (by norm_num [B0])
  have hk : |Aux.W dx dy| ≤ 2 :=
    (Cap77.Geom.plus (Cap77.Geom.prod Cap77.Geom.ec hx) (Cap77.Geom.prod Cap77.Geom.cc hy)).trans (by norm_num [B0])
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
end Peak77

/-! # Controlling both coefficients of the peak pullback -/
namespace Peak77
noncomputable section
set_option autoImplicit false

private theorem pullback (j : Bool) (hw : Ctrl2 j (fun _ => W j) (10^60)) :
    Ctrl j (P j) (G^20) ∧ Ctrl j (T j) (G^20) := by
  have hc : |c| ≤ 1 := Cap77.Geom.cc.trans (by norm_num)
  have he : |e| ≤ 1 := Cap77.Geom.ec.trans (by norm_num)
  have h1 := Form.form_ctrl hw.ctrl0 he hc
  have h2 := Form.form_ctrl hw.ctrl0 hc (show |-e| ≤ 1 by rwa [abs_neg])
  have hbound : G^11 + 4*G^11*10^60 ≤ G^20 := by
    calc
      _ = (1+4*10^60)*G^11 := by ring
      _ ≤ G^12 := G_step (le_trans (by norm_num) (G_ge 61 (by decide))) 11
      _ ≤ G^20 := G_mono (by decide)
  have hp : P j = fun b v u => Form.form j e c b v u * Wv j v u := by
    funext b v u
    exact Form.P_eq j b v u
  have ht : T j = fun b v u => Form.form j c (-e) b v u + Form.form j e c b v u * Wu j v u := by
    funext b v u
    exact Form.T_eq j b v u
  rw [hp,ht]
  exact ⟨(h1.mul hw.ctrl1).mono ((le_add_of_nonneg_left (pow_nonneg G_pos.le 11)).trans hbound),
    (h2.add (h1.mul hw.ctrl2)).mono hbound⟩

theorem P_ctrl (j : Bool) : Ctrl j (P j) (G^20) := (pullback j (Coords.W_ctrl j)).1
theorem T_ctrl (j : Bool) : Ctrl j (T j) (G^20) := (pullback j (Coords.W_ctrl j)).2

end
end Peak77

/-!
# The radial coordinate and its stretch along two nearby radii

The nominal value and its first two derivatives are Lipschitz on the
wall chart. Combining these bounds with the uniform comparisons at
one point avoids differentiating the actual coordinate a third time.
-/
namespace Peak77
open Center77
noncomputable section
set_option autoImplicit false

namespace CurveStretch

private theorem point_bound {u v x : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) : |v+x*u| ≤ 20 := by
  have hw : |x*u| ≤ 19 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hx
  linarith only [abs_add_le v (x*u),hw,hv]

private theorem point_distance {u v x y : ℝ} (hu : |u| ≤ 1) (hxy : |x-y| ≤ G^26*tiny) :
    |(v+x*u)-(v+y*u)| ≤ G^26*tiny := by
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hxy

private theorem nominal_bound {x : ℝ} (hx : |x| ≤ 20) :
    |stretch false x| ≤ 8000 ∧ |deriv (stretch false) x| ≤ 8000 ∧
      |deriv (deriv (stretch false)) x| ≤ 8000 := by
  have h₀ := le_max_right x 0
  have h₂ : max x 0 ≤ 20 := max_le (le_of_abs_le hx) (by norm_num)
  rw [stretch_nominal, stretch_deriv_nominal, stretch_second_nominal,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · linarith [pow_le_pow_left₀ h₀ h₂ 3]
  · linarith [pow_le_pow_left₀ h₀ h₂ 2]
  · linarith

private theorem nominal_lipschitz {x y : ℝ} (hx : |x| ≤ 20) (hy : |y| ≤ 20) :
    |stretch false x - stretch false y| ≤ 1200*|x-y| ∧
    |deriv (stretch false) x - deriv (stretch false) y| ≤ 1200*|x-y| ∧
    |deriv (deriv (stretch false)) x - deriv (deriv (stretch false)) y| ≤ 1200*|x-y| := by
  let v := max x 0
  let w := max y 0
  have v₀ : 0 ≤ v := le_max_right _ _
  have w₀ : 0 ≤ w := le_max_right _ _
  have v₂ : v ≤ 20 := max_le (le_of_abs_le hx) (by norm_num)
  have w₂ : w ≤ 20 := max_le (le_of_abs_le hy) (by norm_num)
  have hw : |v-w| ≤ |x-y| := abs_max_sub_max_le_abs x y 0
  have scale {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1200) : |a*(v-w)| ≤ 1200*|x-y| := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul ha' hw (abs_nonneg _) (by norm_num)
  simp only [stretch_nominal, stretch_deriv_nominal, stretch_second_nominal]
  change |v^3-w^3| ≤ _ ∧ |3*v^2-3*w^2| ≤ _ ∧ |6*v-6*w| ≤ _
  rw [show v^3-w^3=(v^2+v*w+w^2)*(v-w) by ring,
      show 3*v^2-3*w^2=(3*(v+w))*(v-w) by ring, ← mul_sub]
  refine ⟨scale (by positivity) ?_, scale (by positivity) (by linarith),
    scale (by norm_num) (by norm_num)⟩
  linarith [pow_le_pow_left₀ v₀ v₂ 2, pow_le_pow_left₀ w₀ w₂ 2,
    mul_le_mul v₂ w₂ w₀ (by norm_num : (0:ℝ) ≤ 20)]

private theorem perturbed {v w z e : ℝ} (he : tiny ≤ e)
    (h₀ : |v-w| ≤ tiny) (hw : |w| ≤ 8000) (hz : |z| ≤ 8000)
    (h₁ : |w-z| ≤ 1200*e) : PairBound e (10^4) v z := by
  constructor
  · linarith [abs_sub_abs_le_abs_sub v w, tiny_small]
  · linarith
  · linarith [abs_sub_le v w z, tiny_pos]

private theorem pair {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) :
    PairBound (G^26*tiny) (10^4) (stretch true (v+x*u)) (stretch false (v+y*u)) ∧
    PairBound (G^26*tiny) (10^4) (deriv (stretch true) (v+x*u)) (deriv (stretch false) (v+y*u)) ∧
    PairBound (G^26*tiny) (10^4)
      (deriv (deriv (stretch true)) (v+x*u)) (deriv (deriv (stretch false)) (v+y*u)) := by
  have he : tiny ≤ G^26*tiny := le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one)
  have xx := point_bound hu hv hx
  have yy := point_bound hu hv hy
  have zz := mul_le_mul_of_nonneg_left (point_distance (v:=v) hu hxy) (by norm_num : (0:ℝ) ≤ 1200)
  obtain ⟨v₀,v₁,v₂⟩ := nominal_bound xx
  obtain ⟨w₀,w₁,w₂⟩ := nominal_bound yy
  obtain ⟨p₀,p₁,p₂⟩ := nominal_lipschitz xx yy
  exact ⟨perturbed he (stretch_close xx) v₀ w₀ (p₀.trans zz),
         perturbed he (stretch_deriv_close xx) v₁ w₁ (p₁.trans zz),
         perturbed he (stretch_second_close xx) v₂ w₂ (p₂.trans zz)⟩

private theorem rescale {v w u e C : ℝ} (hu : |u| ≤ 1) (p : PairBound e C v w) :
    PairBound e C (v*u) (w*u) := by
  have h (z : ℝ) : |z*u| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) hu
  exact ⟨(h v).trans p.left, (h w).trans p.right, by rw [← sub_mul]; exact (h _).trans p.close⟩

private theorem coord_D (v u x : ℝ) : HasDerivAt (fun r : ℝ => v+r*u) u x := by
  simpa only [id_eq, one_mul] using ((hasDerivAt_id x).mul_const u).const_add v

private theorem compose {u v x y e C : ℝ} {f : Bool → ℝ → ℝ} (hu : |u| ≤ 1)
    (hd : ∀ b, Differentiable ℝ (f b))
    (hv : PairBound e C (f true (v+x*u)) (f false (v+y*u)))
    (hp : PairBound e C (deriv (f true) (v+x*u)) (deriv (f false) (v+y*u))) :
    Twin e C (fun b r => f b (v+r*u)) x y := by
  have h (b : Bool) (r : ℝ) :
      HasDerivAt (fun z => f b (v+z*u)) (deriv (f b) (v+r*u)*u) r :=
    (hd b (v+r*u)).hasDerivAt.comp (h := fun z => v+z*u) r (coord_D v u r)
  refine ⟨(h true x).differentiableAt, (h false y).differentiableAt, hv, ?_⟩
  rw [(h true x).deriv, (h false y).deriv]
  exact rescale hu hp

end CurveStretch
open CurveStretch

theorem coord_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) : Twin (G^26*tiny) (10^2) (fun _ r => v+r*u) x y := by
  have he : 0 ≤ G^26*tiny := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le
  refine ⟨(coord_D v u x).differentiableAt, (coord_D v u y).differentiableAt, ?_, ?_⟩
  · exact ⟨(point_bound hu hv hx).trans (by norm_num), (point_bound hu hv hy).trans (by norm_num),
      (point_distance (v:=v) hu hxy).trans (le_mul_of_one_le_left he (by norm_num))⟩
  · rw [(coord_D v u x).deriv, (coord_D v u y).deriv]
    exact Cap75.PairBound.equal he (hu.trans (by norm_num))

theorem stretch_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) :
    Twin (G^26*tiny) (10^4) (fun b r => stretch b (v+r*u)) x y := by
  obtain ⟨h,h',_⟩ := pair hu hv hx hy hxy
  exact compose hu (fun b => (stretch_smooth b).differentiable (by norm_num)) h h'

theorem stretchD_twin {u v x y : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hx : |x| ≤ 19) (hy : |y| ≤ 19)
    (hxy : |x-y| ≤ G^26*tiny) :
    Twin (G^26*tiny) (10^4) (fun b r => deriv (stretch b) (v+r*u)) x y := by
  obtain ⟨_,h,h'⟩ := pair hu hv hx hy hxy
  have hd (b : Bool) : ContDiff ℝ 1 (deriv (stretch b)) := (stretch_smooth b).deriv'
  exact compose (f := fun b => deriv (stretch b)) hu
    (fun b => (hd b).differentiable (by norm_num)) h h'

end
end Peak77

/-! # Estimates using powers of a common lower bound for the reciprocal ellipse distance -/
namespace Peak77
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
    (hu : Twin (G^26*tiny) (10^2) u x y) (hv : Twin (G^26*tiny) (10^22) v x y)
    (ht : tile j (u true x) (v true x)) (ht' : tile j (u false y) (v false y)) :
    Twin fine (G^21) (fun b z => f b (u b z) (v b z)) x y := by
  have hp := tiny_pos
  have hg := G_pos
  have hh : tiny ≤ G^26*tiny := le_mul_of_one_le_left hp.le (one_le_pow₀ G_one)
  have hi : 10^23*G^26 ≤ G^30 := (G_step (G_ge 23 (by decide)) 26).trans (G_mono (by decide))
  have he : tiny+(10^2+10^22)*(G^26*tiny) ≤ fine := by
    unfold fine
    linarith only [hp, hh, mul_le_mul_of_nonneg_right hi hp.le]
  have ha : 10^23*G^20 ≤ G^21 := G_step (G_ge 23 (by decide)) 20
  exact (h.curve hu hv (by positivity) fine_large he ht ht').mono fine_nonneg
    (by linarith only [h.val.nonneg,ha])

theorem _root_.Cap75.Twin.peak_mul {m n : ℕ}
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

theorem _root_.Cap75.Twin.peak_add {m n : ℕ} (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(max m n+1)) (fun b t => u b t + v b t) x y :=
  (h.add g).mono fine_nonneg (powMax m n)
theorem _root_.Cap75.Twin.peak_sub {m n : ℕ} (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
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
end Peak77

/-! # Comparing the angular coordinates at two nearby radii -/
namespace Peak77
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "δ" => G^26*tiny
private theorem he : 0 ≤ δ := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le

namespace Radial
variable {x y s : ℝ}

theorem factor : Twin δ (10^5) (fun b _ => (stretch b 1)⁻¹) x y := by
  have h := (stretch_twin (v:=1) (u:=0) (x:=0) (y:=0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simpa using he)).val
  simp only [mul_zero,add_zero] at h
  have hi := h.inv he (show (0:ℝ)<2 by norm_num) (Coords.stretch_one true).1 (Coords.stretch_one false).1
  exact Cap75.Twin.constant he (hi.mono he (by norm_num))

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
  v' : Twin δ 1 (fun _ _ => cos s) x y
  vs : Twin δ (10^3) (fun _ r => -r*sin s) x y
  yval : Twin δ (10^2) (fun _ r => Y s r) x y
  y' : Twin δ 1 (fun _ _ => sin s) x y
  ys : Twin δ (10^3) (fun _ r => r*cos s) x y
  st : Twin δ (10^4) (fun b r => stretch b (Y s r)) x y
  sd : Twin δ (10^4) (fun b r => deriv (stretch b) (Y s r)) x y

theorem pieces (hx : |x| ≤ 19) (hy : |y| ≤ 19) (hxy : |x-y| ≤ δ) : Pieces s x y := by
  have hu := abs_sin_le_one s
  have hv := abs_cos_le_one s
  have h0 : |(1:ℝ)| ≤ 1 := by norm_num
  have hr := coord_twin (v:=0) h0 (by norm_num) hx hy hxy
  simp only [mul_one,zero_add] at hr
  have hs := Cap75.Twin.const (x:=x) (y:=y) he hu
  have hc := Cap75.Twin.const (x:=x) (y:=y) he hv
  exact ⟨coord_twin hv (by norm_num [v0]) hx hy hxy,hc,(hr.neg.mul hs he).mono he (by norm_num),
    coord_twin hu h0 hx hy hxy,hs,(hr.mul hc he).mono he (by norm_num),
    stretch_twin hu h0 hx hy hxy,stretchD_twin hu h0 hx hy hxy⟩

namespace Pieces
variable (h : Pieces s x y)
include h

private theorem offset : Twin δ (10^3) (fun _ r => V s r-u0) x y := by
  have hu : |u0| ≤ 1 := abs_le.mpr ⟨by linarith only [u0_bounds.1],by linarith only [u0_bounds.2]⟩
  exact (h.v.sub (Cap75.Twin.const he hu)).mono he (by norm_num)

private theorem ratio : Twin δ (10^10) (fun b r => z b (Y s r)-1) x y := by
  simp only [z,div_eq_mul_inv]
  have h1 := Cap75.Twin.const (x:=x) (y:=y) he (show |(1:ℝ)| ≤ 1 by norm_num)
  exact ((h.st.mul factor he).sub h1).mono he (by norm_num)

theorem coord (j : Bool) : Twin δ (10^22) (fun b r => X j b s r) x y := by
  cases j
  · exact (h.offset.mul h.ratio he).mono he (by norm_num)
  · have h1 := Cap75.Twin.const (x:=x) (y:=y) he (show |(1:ℝ)| ≤ 1 by norm_num)
    exact (h1.sub h.yval).mono he (by norm_num)

theorem uv (j : Bool) : Twin δ (10^10) (fun b r => Uv j b (Y s r)) x y := by
  cases j
  · exact h.ratio
  · exact Cap75.Twin.const he (by norm_num : |(0:ℝ)| ≤ 10^10)

theorem uy (j : Bool) : Twin δ (10^14) (fun b r => Uy j b (V s r) (Y s r)) x y := by
  cases j
  · simp only [Uy,Bool.false_eq_true,↓reduceIte,div_eq_mul_inv]
    exact (h.offset.mul (h.sd.mul factor he) he).mono he (by norm_num)
  · exact Cap75.Twin.const he (by norm_num : |(-1:ℝ)| ≤ 10^14)

theorem dep (j : Bool) : Twin δ (10^22) (fun b r => depthY j b (Y s r)) x y := by
  cases j
  · simp only [depthY,Bool.false_eq_true,↓reduceIte,pow_two]
    have h1 := Cap75.Twin.const (x:=x) (y:=y) he (show |(3:ℝ)| ≤ 3 by norm_num)
    exact (h.sd.sub ((h1.mul (h.yval.mul h.yval he) he).add (rate_bound Ctrl.ep))).mono he (by norm_num)
  · exact Cap75.Twin.const he (by norm_num : |(0:ℝ)| ≤ 10^22)

theorem xr (j : Bool) : Twin δ (10^22) (fun b r => Xr j b s r) x y :=
  (((h.uv j).mul h.v' he).add ((h.uy j).mul h.y' he)).mono he (by norm_num)
theorem xs (j : Bool) : Twin δ (10^22) (fun b r => Xs j b s r) x y :=
  (((h.uv j).mul h.vs he).add ((h.uy j).mul h.ys he)).mono he (by norm_num)
end Pieces
end Radial
end
end Peak77

/-! # Angular and radial components along two neighboring peak rays -/
namespace Peak77
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "δ" => G^26*tiny

def ar (j b : Bool) (s r : ℝ) :=
  d1 (B j b) (V s r) (X j b s r)*cos s +
  d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY j b (Y s r)*sin s

def az (j b : Bool) (s r : ℝ) :=
  d1 (B j b) (V s r) (X j b s r)*(-r*sin s) +
  d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY j b (Y s r)*(r*cos s)

structure Components (j : Bool) (s x y : ℝ) : Prop where
  ar' : Twin fine (G^27) (fun b => ar j b s) x y
  az' : Twin fine (G^27) (fun b => az j b s) x y
  pr : Twin fine (G^27) (fun b => rad j b s) x y
  wz : Twin fine (G^27) (fun b => ang j b s) x y

variable {x y s : ℝ} {j : Bool}

private theorem grow {f : FN₁} {a : ℝ} (h : Twin δ a f x y) (ha : a ≤ 10^22) :
    Twin fine (G^1) f x y :=
  (h.enlarge fine_large).mono fine_nonneg (by rw [pow_one];exact ha.trans (G_ge 22 (by decide)))

private theorem dot {p q u v : FN₁}
    (hp : Twin fine (G^21) p x y) (hq : Twin fine (G^21) q x y)
    (hu : Twin fine (G^1) u x y) (hv : Twin fine (G^1) v x y) :
    Twin fine (G^24) (fun b t => p b t*u b t+q b t*v b t) x y :=
  (hp.peak_mul hu).peak_add (hq.peak_mul hv)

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
  have dr := grow (g.dep j) le_rfl
  have yr := grow g.y' (by norm_num)
  have ya := grow g.ys (by norm_num)
  exact ⟨((dot bx bu vr xr).peak_add (dr.peak_mul yr)).mono fine_nonneg (G_mono (by decide)),
    ((dot bx bu va xa).peak_add (dr.peak_mul ya)).mono fine_nonneg (G_mono (by decide)),
    (dot formV formU vr xr).mono fine_nonneg (G_mono (by decide)),
    (dot formV formU va xa).mono fine_nonneg (G_mono (by decide))⟩

theorem rate_bound : Twin fine (G^0) (fun b _ => rate b) x y := by
  rw [pow_zero]
  exact (Radial.rate_bound Ctrl.rate).enlarge fine_large

end
end Peak77
