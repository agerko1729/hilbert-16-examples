import Quartic77.Macro.LOSource
import Quartic77.Macro.RCFormulaBase

/-! # The low central test in terms of two one-dimensional integrals -/

namespace Low77
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW H₁ H₂ delta)
export Late77 (Q K Q' K' T' R)
noncomputable section
set_option autoImplicit false

def weight (F : ℝ) := Real.exp (Chart.m*F)
def test (F : ℝ) := Center77.Nominal.test (Chart.T-F)
def x (j : Bool) (F : ℝ) := if j then (Center77.Nominal.ends (Chart.T-F)).2
  else (Center77.Nominal.ends (Chart.T-F)).1

structure Good (F : ℝ) : Prop where
  contacts : Center77.Nominal.Contacts (Chart.T-F) (x false F) (x true F)
  left : x false F < 0
  right : 1/100 < x true F
  range : 2/10^37 < Chart.T-F ∧ Chart.T-F < 32

/-- The first coordinate U has index true, the second coordinate W false. -/
def C (i : Bool) : ℝ := if i then (Data.q:ℝ) else (Data.p:ℝ)
def d (i : Bool) := if i then -delta else delta
def X (i : Bool) := if i then wallU else wallW
def B (i : Bool) := if i then EllipseRef77.zu else EllipseRef77.zw
def H (i : Bool) := if i then H₂ else H₁

theorem C_pos (i : Bool) : 0 < C i := by
  cases i
  · exact lt_trans (by norm_num) Chart.p_bounds.1
  · exact lt_trans (by norm_num) Chart.q_bounds.1

def Z (i : Bool) (F : ℝ) := Source.Z F (d i) (C_pos i)
def k (i : Bool) (F : ℝ) := Source.K F (d i) (C_pos i)
def a (i : Bool) : ℝ := if i then (Data.a3:ℝ) else (Data.a0:ℝ)
def b (i : Bool) : ℝ := if i then (Data.a4:ℝ) else (Data.a1:ℝ)
def c (i : Bool) : ℝ := if i then (Data.a5:ℝ) else (Data.a2:ℝ)
def beta (i : Bool) := c i/(2*(Chart.m+1))
def P (i : Bool) (z : ℝ) := z^(Chart.m-1:ℝ)*(a i+b i*z+c i*z^2+beta i*z^2)

def A (i : Bool) (F s : ℝ) := H i (Z i F s) /
  (Z i F s * (C i * Z i F s + Chart.m * k i F s))
def D (i : Bool) (F s : ℝ) := (P i (Z i F s)-P i (B i s))/weight F
def mass (f : Bool → ℝ → ℝ → ℝ) (F t : ℝ) :=
  (∫ s in 0..X true t, f true F s) - ∫ s in 0..X false t, f false F s

def cut (t : ℝ) := ∫ s in 0..t, R s
def core (t : ℝ) := Aux.T t/Chart.m + (wallW t*beta false-wallU t*beta true)*(Q t)^2
def E (F t : ℝ) := (Q t)^(Chart.m-1:ℝ)*core t +
  mass (fun i f s => P i (Z i f s)) F t
def E0 (t : ℝ) := (Q t)^(Chart.m-1:ℝ)*core t +
  mass (fun i _ s => P i (B i s)) 0 t
def diff (v : ℝ → ℝ) (F : ℝ) := v (x true F) - v (x false F)
def shift (j : Bool) (F : ℝ) := (E0 (x j F)-E0 (EllipseRef77.epX j))/weight F
def ref (F : ℝ) := EllipseRef77.A^(Chart.m-1:ℝ)*EllipseRef77.reference/weight F

theorem Z_pos (i : Bool) (F s : ℝ) : 0 < Z i F s := Real.exp_pos _
theorem k_pos (i : Bool) (F s : ℝ) : 0 < k i F s := Real.exp_pos _
theorem weight_pos (F : ℝ) : 0 < weight F := Real.exp_pos _

end
end Low77
