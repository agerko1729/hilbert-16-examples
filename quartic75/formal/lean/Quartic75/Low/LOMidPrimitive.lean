import Quartic75.Low.LOMidData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The elementary primitive of the reference density on the W axis -/
namespace LowChord.Mid
open Quartic75
noncomputable section
set_option autoImplicit false
namespace Prim
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "m" => Chart.m

def scale := Real.sqrt ((q-p)/(p-1))
def a := (m-1)*(Data.a0:ℝ)*p/(2*(p-1)^2)
def b := (a + m*(Data.a1:ℝ)/(p-1)) / scale
def c := (m+3/2)*(Data.a2:ℝ)/p
def den (s : ℝ) := 1+(scale*s)^2
def V (s : ℝ) := a*s/den s + b*Real.arctan (scale*s) + c*s

private theorem p_pos : 0 < p := C_pos false
private theorem pm_pos : 0 < p-1 := by linarith only [p_range.1]
private theorem ratio_pos : 0 < (q-p)/(p-1) :=
  div_pos (by linarith only [q_range.1,p_range.2]) pm_pos

theorem scale_pos : 0 < scale := Real.sqrt_pos.mpr ratio_pos
theorem scale_sq : scale^2 = (q-p)/(p-1) := Real.sq_sqrt ratio_pos.le
theorem den_pos (s : ℝ) : 0 < den s := by unfold den; positivity

private theorem base (s : ℝ) : B false s = (p-1)*den s/p := by
  change 1-1/p + (q-p)*s^2/p = _
  rw [den,mul_pow,scale_sq]
  field_simp [p_pos.ne',pm_pos.ne']

theorem value (s : ℝ) : W₀ s = 2*a/(den s)^2 + (b*scale-a)/den s + c := by
  unfold W₀ density
  rw [base]
  change ((m-1)*(Data.a0:ℝ)+m*(Data.a1:ℝ)*_+(m+3/2)*(Data.a2:ℝ)*_^2)/(p*_^2) = _
  unfold b a c
  field_simp [p_pos.ne',pm_pos.ne',scale_pos.ne',(den_pos s).ne']
  ring

theorem cont : Continuous W₀ := by
  rw [show W₀ = _ from funext value]
  have hd : Continuous den := by unfold den; fun_prop
  have hp (s : ℝ) := (den_pos s).ne'
  exact ((continuous_const.div (hd.pow 2) (fun s => pow_ne_zero _ (hp s))).add
    (continuous_const.div hd hp)).add continuous_const

theorem derivative (s : ℝ) : HasDerivAt V (W₀ s) s := by
  have hs := hasDerivAt_id' s
  have ht := hs.const_mul scale
  have hd := (ht.pow 2).const_add 1
  have ha := (hs.const_mul a).div hd (den_pos s).ne'
  have hb := ((Real.hasDerivAt_arctan (scale*s)).comp s ht).const_mul b
  apply ((ha.add hb).add (hs.const_mul c)).congr_deriv
  rw [value]
  dsimp only [den,Pi.pow_apply]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring
end Prim

def J (l a b : ℝ) := (∫ s in l..a, W₀ s) + (∫ s in l..b, W₀ s)
def jL (l : ℝ) := J l (89995/10^6) (282450/10^6)
def jU (l : ℝ) := J l (9002/10^5) (284/1000)

theorem J_eq (l a b : ℝ) : J l a b = Prim.V a + Prim.V b - 2*Prim.V l := by
  have hp (t : ℝ) : (∫ s in l..t, W₀ s) = Prim.V t - Prim.V l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => Prim.derivative s) (Prim.cont.intervalIntegrable _ _)
  rw [J,hp,hp]
  ring

end
end LowChord.Mid
