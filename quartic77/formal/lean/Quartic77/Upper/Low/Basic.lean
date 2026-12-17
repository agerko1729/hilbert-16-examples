import Quartic77.Upper.Exterior.DividedEdge
import Quartic77.Upper.Exterior.WholeWindow
import Quartic77.Macro.TurnLog
import Quartic77.Macro.TurnBoxes

/-! # The exterior interval that contains the saddle height -/
namespace Lower77.Low
open Quartic77.Fixed Set
open Low77 (weight)
open Quartic77.Fixed.Dyadic.Contact (height)
noncomputable section
set_option autoImplicit false
variable {F x z : ℝ}

structure Domain (F : ℝ) : Prop where
  lo : -5541/1000 ≤ F
  hi : Real.exp F ≤ 4818/100000

theorem Domain.positive (h : Domain F) : 39/10000 ≤ Real.exp F := by
  have hl := Low77.Turn.LogOK.bounds (l:=39) (r:=39) (n:=10000)
    (u:= -5650) (v:= -5541) (m:=1000) (by decide +kernel) (x:=39/10000) (by norm_num)
  push_cast at hl
  exact (Real.log_le_iff_le_exp (by norm_num)).mp (hl.2.trans h.lo)

theorem Domain.upper (h : Domain F) : F ≤ -1/2 := by linarith only [h.hi,Real.add_one_le_exp F]

theorem wpow (F : ℝ) : weight F = (Real.exp F)^2789 := by
  rw [weight,Chart.m_eq,← Real.exp_nat_mul]
  norm_cast

theorem power (F : ℝ) (h : 0 < z) : z^2789*kAt F z = weight F := by
  rw [Peak77.Whole.k_eq h,Peak77.Whole.height]
  have hp := Peak77.Coords.q_pos
  unfold weight
  field_simp

theorem ratio (F : ℝ) (h : 0 < z) : kAt F z = (Real.exp F / z)^2789 := by
  rw [div_pow,←wpow,eq_div_iff (pow_pos h _).ne',mul_comm]
  exact power F h

theorem tinyK (F : ℝ) (he : Real.exp F ≤ 4818/100000) (hz : 49/1000 ≤ z) :
    kAt F z ≤ 1/10^20 := by
  have hp : 0 < z := by linarith only [hz]
  rw [ratio F hp]
  have h : Real.exp F / z ≤ 2409/2450 := (div_le_iff₀ hp).mpr (by linarith only [he,hz])
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  have a : (2409:ℤ)^2789*10^20 ≤ 2450^2789 := by decide +kernel
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast a

structure Hit (F x : ℝ) : Prop where
  pos : 0 < Q x
  neg : K x < 0
  level : height x = F

theorem Hit.k (h : Hit F x) : kAt F (Q x) = -K x := by
  exact Peak77.Nominal.kAt_eq (u:=wallU x) (w:=wallW x) h.neg h.level

theorem Hit.pow (h : Hit F x) : (Q x)^2789 * (-K x) = weight F := by
  rw [←h.k, power F h.pos]

theorem Hit.inner (h : Hit F x) (hf : Domain F) (hh : 49/1000 ≤ Q x) : -K x ≤ 1/10^20 := by
  rw [←h.k];exact tinyK F hf.hi hh

theorem at_ellipse (j : Bool) :
    (if j then 49299/10^6 else 904453/10^6 : ℝ) ≤ Q (Low77.epX j) ∧
      Q (Low77.epX j) ≤ (if j then 49300/10^6 else 904454/10^6 : ℝ) := by
  have hp := Low77.Fine.QF (Low77.Fine.EF j)
  cases j
  · have ht := hp.range 904453 904454 (10^6) (by decide +kernel)
    push_cast at ht
    simp only [Bool.false_eq_true,if_false]
    constructor <;>linarith only [ht.1,ht.2]
  · have ht := hp.range 49299 49300 (10^6) (by decide +kernel)
    push_cast at ht
    simp only [if_true]
    constructor <;>linarith only [ht.1,ht.2]

end
end Lower77.Low
