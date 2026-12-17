import Quartic77.Flow.CCTile

/-! # Regular forms on both sides of the central cut -/

namespace Center77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

export Cap77 (alpha_eq theta_linear psi_linear)

theorem P_true (j : Bool) (X t : ℝ) :
    P j true X t = Aux.theta (point j X t).1 (point j X t).2 1 0 := rfl
theorem V_true (j : Bool) (X t : ℝ) :
    V j true X t = Aux.theta (point j X t).1 (point j X t).2 0 (sgn j) := rfl

theorem P_false (j : Bool) (X t : ℝ) : P j false X t = Quartic77.Fixed.Dyadic.ChordForm.psi
    (point j X t).1 (Geom.u j X t) (Geom.w j X t) (Data.c:ℝ) (Data.e:ℝ) := by
  simp [P,theta,Geom.u,Geom.w,Aux.U,Aux.W]

theorem V_false (j : Bool) (X t : ℝ) : V j false X t = Quartic77.Fixed.Dyadic.ChordForm.psi
    (point j X t).1 (Geom.u j X t) (Geom.w j X t) (-(Data.e:ℝ)*sgn j) ((Data.c:ℝ)*sgn j) := by
  simp [V,theta,Geom.u,Geom.w,Aux.U,Aux.W]

namespace Form
open Geom
variable (j : Bool)

def den (b : Bool) (X t : ℝ) :=
  Z j X t * L j b X t - ep b * (Data.gamma:ℝ) * Aux.T (point j X t).1

def df (i k : ℝ) (b : Bool) (X t : ℝ) :=
  Aux.dQ (u j X t) (w j X t) i k / Z j X t +
    (Data.nu:ℝ) * ((Aux.dK (u j X t) (w j X t) i k + ep b * Aux.shift i k) / L j b X t)

def om (i k : ℝ) (b : Bool) (X t : ℝ) :=
  Aux.omega (u j X t) (w j X t) i k + ep b * Aux.correction (u j X t) (w j X t) i k

def form (dx dy : ℝ) (b : Bool) (X t : ℝ) :=
  (om j (Aux.U dx dy) (Aux.W dx dy) b X t + ep b * Aux.b (point j X t).1 * dx -
    Aux.T (point j X t).1 * df j (Aux.U dx dy) (Aux.W dx dy) b X t) / den j b X t

theorem form_eq (dx dy : ℝ) (b : Bool) (X t : ℝ) :
    form j dx dy b X t = theta b (point j X t).1 (point j X t).2 dx dy := by
  cases b
  · simp only [form,om,df,den,Z,L,Cap77.Geom.sl,u,w,ep,theta,Bool.false_eq_true,if_false,
      zero_mul,add_zero,sub_zero,Quartic77.Fixed.Dyadic.ChordForm.psi,Quartic77.Fixed.Dyadic.ChordForm.df,Cap77.Geom.nu_eq]
    ring
  · rfl

theorem x_size {X t : ℝ} (h : tile j X t) : |(point j X t).1| ≤ 1 := by
  have hz := Zpos h
  rw [Qid] at hz
  rw [abs_le]
  constructor <;> nlinarith only [hz,sq_nonneg (point j X t).2]

theorem y_size {X t : ℝ} (h : tile j X t) : |(point j X t).2| ≤ 1 :=
  (y_abs h).trans (by norm_num)

theorem sgn_size : |sgn j| ≤ 1 := by cases j <;> norm_num [sgn]

theorem den_lower (b : Bool) (X t : ℝ) (h : tile j X t) : 1/(400*G) ≤ den j b X t := by
  obtain ⟨hz,_,hl,_⟩ := Geom.range (b:=b) h
  have hg := G_pos
  have h₁ := mul_le_mul hz hl (by positivity) (Zpos h).le
  have h₂ := (le_abs_self _).trans (Cap77.Geom.prod
    (Cap77.Geom.prod (ep_tiny b) Cap77.Form.gamma_size) (Cap77.Form.T_size (x_size j h)))
  have ht : tiny*1*24 ≤ 1/(400*G) := by
    have hh : G*tiny ≤ 1/G := by
      simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
    have hk : (9600:ℝ) ≤ G := le_trans (by norm_num) (G_ge 4 (by decide))
    rw [show 1/(400*G) = (1/G)/400 by ring]
    linarith only [hh,mul_le_mul_of_nonneg_right hk tiny_pos.le]
  have hi : (1/100:ℝ) * (1/(2*G)) = 2 * (1/(400*G)) := by ring
  unfold den
  linarith only [h₁,h₂,ht,hi]

end Form

theorem thetaDen_pos {j : Bool} {X t : ℝ} (h : tile j X t) :
    0 < Aux.thetaDen (point j X t).1 (point j X t).2 :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) G_pos)) (Form.den_lower j true X t h)

end
end Center77
