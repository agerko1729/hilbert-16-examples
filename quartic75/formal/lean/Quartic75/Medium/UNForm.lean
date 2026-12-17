import Quartic75.Medium.LNForm
import Quartic75.Medium.UNEnergyData

/-! # The actual and limiting regular forms above the cut -/
namespace Mid75.Upper
open Quartic75
noncomputable section
set_option autoImplicit false

theorem P_true (X t : ℝ) : P true X t = Aux.theta (point X t).1 (point X t).2 1 0 := rfl
theorem V_true (X t : ℝ) : V true X t = Aux.theta (point X t).1 (point X t).2 0 1 := rfl

theorem P_false (X t : ℝ) : P false X t = Dyadic.ChordForm.psi (point X t).1
    (Aux.U (point X t).1 (point X t).2) (Aux.W (point X t).1 (point X t).2)
    (Data.c:ℝ) (Data.e:ℝ) := by
  simp [P,theta,Aux.U,Aux.W]

theorem V_false (X t : ℝ) : V false X t = Dyadic.ChordForm.psi (point X t).1
    (Aux.U (point X t).1 (point X t).2) (Aux.W (point X t).1 (point X t).2)
    (-(Data.e:ℝ)) (Data.c:ℝ) := by
  simp [V,theta,Aux.U,Aux.W]

namespace Form
open Mid75.Upper.Geom

def den (b : Bool) (X t : ℝ) :=
  Z X t * L b X t - ep b * (Data.gamma:ℝ) * Aux.T (point X t).1

def df (i j : ℝ) (b : Bool) (X t : ℝ) :=
  Aux.dQ (u X t) (w X t) i j / Z X t +
    (Data.nu:ℝ) * ((Aux.dK (u X t) (w X t) i j + ep b * Aux.shift i j) / L b X t)

def om (i j : ℝ) (b : Bool) (X t : ℝ) :=
  Aux.omega (u X t) (w X t) i j + ep b * Aux.correction (u X t) (w X t) i j

def form (dx dy : ℝ) (b : Bool) (X t : ℝ) :=
  (om (Aux.U dx dy) (Aux.W dx dy) b X t + ep b * Aux.b (point X t).1 * dx -
    Aux.T (point X t).1 * df (Aux.U dx dy) (Aux.W dx dy) b X t) / den b X t

theorem form_eq (dx dy : ℝ) (b : Bool) (X t : ℝ) :
    form dx dy b X t = theta b (point X t).1 (point X t).2 dx dy := by
  cases b
  · simp only [form,om,df,den,Z,L,Mid75.Geom.sl,u,w,ep,theta,Bool.false_eq_true,if_false,
      zero_mul,add_zero,sub_zero,Dyadic.ChordForm.psi,Dyadic.ChordForm.df,Mid75.Geom.nu_eq]
    ring
  · rfl

theorem x_size {X t : ℝ} (h : tile X t) : |(point X t).1| ≤ 1 := by
  unfold tile at h
  rw [abs_le]
  constructor <;> nlinarith only [h,sq_nonneg (point X t).2]

theorem y_size {X t : ℝ} (h : tile X t) : |(point X t).2| ≤ 1 := by
  unfold tile at h
  rw [abs_le]
  constructor <;> nlinarith only [h,sq_nonneg (point X t).1]

theorem den_lower (b : Bool) (X t : ℝ) (h : tile X t) : 1/30 ≤ den b X t := by
  obtain ⟨hz,_,hl,_⟩ := Geom.range (b:=b) h
  have h₁ := mul_le_mul hz hl (by norm_num) (le_trans (by norm_num) hz)
  have h₂ := (le_abs_self _).trans (Mid75.Geom.prod
    (Mid75.Geom.prod (Mid75.Geom.ep_size b) Mid75.Form.gamma_size) (Mid75.Form.T_size (x_size h)))
  unfold den
  linarith only [h₁,h₂]

end Form

theorem thetaDen_pos {X t : ℝ} (h : tile X t) :
    0 < Aux.thetaDen (point X t).1 (point X t).2 :=
  lt_of_lt_of_le (by norm_num) (Form.den_lower true X t h)

#print axioms Form.form_eq
#print axioms thetaDen_pos

end
end Mid75.Upper
