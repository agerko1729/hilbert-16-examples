import Quartic75.Exterior.EPThetaBase
import Quartic75.Exterior.EPCoordsBound
import Quartic75.Flow.LMForm

/-! # The regular form on the negative-level peak charts -/
namespace Peak75
open Quartic75
noncomputable section
set_option autoImplicit false
export Cap75 (alpha_eq theta_linear psi_linear)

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
      form,om,df,den,Q,L,ep,zero_mul,add_zero,sub_zero,Dyadic.ChordForm.psi,
      Dyadic.ChordForm.df,Cap75.Geom.nu_eq]
    ring
  · simp only [theta,if_true,Aux.theta,Aux.dfstar,Coords.Uid,Coords.Wid,den_eq]
    rfl

theorem x_size {v u : ℝ} (h : tile j v u) : |(point j v u).1| ≤ 1 := by
  have hz : 75/1000 ≤ Chart.Q (point j v u).1 (point j v u).2 := by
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
  have h₂ := (neg_le_abs _).trans (Cap75.Geom.prod
    (Cap75.Geom.prod (Center75.Geom.ep_tiny b) Cap75.Form.gamma_size) (Cap75.Form.T_size (x_size j h)))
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

#print axioms thetaDen_neg
end
end Peak75
