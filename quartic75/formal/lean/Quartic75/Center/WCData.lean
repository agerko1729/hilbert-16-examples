import Quartic75.Medium.MCDensityBase
import Quartic75.Center.CCData

/-! # Test at the widest of the twelve short chord intervals -/
namespace WideChord
noncomputable section
open Quartic75 Dyadic Set
export MidChord (Q K f df X den num)
set_option autoImplicit false

def domain : Set ℝ := Ioo (-799/10000) (9116/100000)
def left : Set ℝ := Ioo (-7987/100000) (-7977/100000)
def right : Set ℝ := Ioo (91154/1000000) (91156/1000000)
def span : Set ℝ := Ioo (92532/100000) (92727/100000)
def A (b : ℝ) : ℝ := Classical.epsilon (fun a => a ∈ left ∧ f a = f b)
def h (b : ℝ) := Chart.T - f b

def k (z b : ℝ) := Real.exp (Chart.m*(f b - Real.log z))
def u (z b : ℝ) := Real.sqrt (((Data.q:ℝ)*(1-z)-1+k z b)/ChordForm.delta)
def w (z b : ℝ) := -Real.sqrt ((1-(Data.p:ℝ)*(1-z)-k z b)/ChordForm.delta)
def wall (x : ℝ) := num x / den x
def arc (z b : ℝ) := (ChordForm.H₂ z * u z b - ChordForm.H₁ z * w z b)/(z^2*k z b)
def I (b : ℝ) := (∫ x in A b..b, wall x) + (∫ z in Q b..Q (A b), arc z b)

theorem left_sub : left ⊆ domain :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)
theorem right_sub : right ⊆ domain :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)
theorem left_lt {a b : ℝ} (ha : a ∈ left) (hb : b ∈ right) : a < b := by
  linarith only [ha.2,hb.1]

end
end WideChord
