import Quartic75.Medium.LNFormBase
import Quartic75.Medium.LNEnergyData

/-! # A common rational expression for both regular forms on the lower cap -/
namespace Mid75
open Quartic75
noncomputable section
set_option autoImplicit false

theorem P_true (X t : ℝ) : P true X t = Aux.theta (point X t).1 (point X t).2 a 0 := rfl
theorem V_true (X t : ℝ) : V true X t = Aux.theta (point X t).1 (point X t).2 0 (-a^2) := rfl

theorem P_false (X t : ℝ) : P false X t = Dyadic.ChordForm.psi (point X t).1
    (Aux.U (point X t).1 (point X t).2) (Aux.W (point X t).1 (point X t).2)
    ((Data.c:ℝ)*a) ((Data.e:ℝ)*a) := by
  simp [P,theta,Aux.U,Aux.W]

theorem V_false (X t : ℝ) : V false X t = Dyadic.ChordForm.psi (point X t).1
    (Aux.U (point X t).1 (point X t).2) (Aux.W (point X t).1 (point X t).2)
    ((Data.e:ℝ)*a^2) (-(Data.c:ℝ)*a^2) := by
  simp [V,theta,Aux.U,Aux.W]

namespace Form
open Geom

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
  · simp only [form,om,df,den,Z,L,sl,u,w,ep,theta,Bool.false_eq_true,if_false,
      zero_mul,add_zero,sub_zero,Dyadic.ChordForm.psi,Dyadic.ChordForm.df,nu_eq]
    ring
  · rfl

theorem t0_size : |(Data.t0:ℝ)| ≤ 6 := by exact_mod_cast Data.t0_size
theorem t1_size : |(Data.t1:ℝ)| ≤ 6 := by exact_mod_cast Data.t1_size
theorem t3_size : |(Data.t3:ℝ)| ≤ 6 := by exact_mod_cast Data.t3_size
theorem t5_size : |(Data.t5:ℝ)| ≤ 6 := by exact_mod_cast Data.t5_size
theorem gamma_size : |(Data.gamma:ℝ)| ≤ 1 := by exact_mod_cast Data.gamma_size

theorem T_size {x : ℝ} (h : |x| ≤ 1) : |Aux.T x| ≤ 24 := by
  have hp (n : ℕ) : |x^n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  exact (plus (plus (plus t0_size (prod t1_size h))
    (prod t3_size (hp 3))) (prod t5_size (hp 5))).trans (by norm_num)

/-- This positive lower bound also controls the reciprocal and its derivatives. -/
theorem den_lower (b : Bool) (X t : ℝ) (h : tile X t) : 1/20 ≤ den b X t := by
  obtain ⟨hz,_,hl,_⟩ := Geom.range (b:=b) h
  have h₁ := mul_le_mul hz hl (by norm_num) (Zpos h).le
  have h₂ := (le_abs_self _).trans (prod (prod (ep_size b) gamma_size)
    (T_size ((plane h).1.trans (by norm_num))))
  unfold den
  linarith only [h₁,h₂]

end Form

theorem thetaDen_pos {X t : ℝ} (h : tile X t) :
    0 < Aux.thetaDen (point X t).1 (point X t).2 :=
  lt_of_lt_of_le (by norm_num) (Form.den_lower true X t h)

#print axioms Form.form_eq
#print axioms thetaDen_pos

end
end Mid75
