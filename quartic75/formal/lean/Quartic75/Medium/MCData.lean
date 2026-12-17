import Quartic75.Tangency.DYForm

/-! # Chord test parametrized by its right endpoint -/
namespace MidChord
open Quartic75 Dyadic Set
noncomputable section
set_option autoImplicit false

def domain : Set ℝ := Ioo (22/10000) (66/10000)
def left : Set ℝ := Ioo (24/10000) (38/10000)
def right : Set ℝ := Ioo (547/100000) (642/100000)

abbrev Q := Contact.Q
abbrev K := Contact.K
abbrev f := Contact.height
def df (x : ℝ) := (-2*x) / Q x + 2*(Contact.b-Contact.a*x) / (Chart.m*K x)
def v (b : ℝ) := Real.sqrt (Chart.T - f b)
def h (b : ℝ) := 3000^2 * (Chart.T - f b)
def A (b : ℝ) : ℝ := Classical.epsilon (fun a => a ∈ left ∧ f a = f b)
def I (b : ℝ) := ChordForm.chord (v b)

def k (x b : ℝ) := Real.exp (Chart.m * (f b - Real.log (Q x)))
def u (x b : ℝ) := Real.sqrt (((Data.q:ℝ)*(1-Q x)-1+k x b) / ChordForm.delta)
def w (x b : ℝ) := -Real.sqrt ((1-(Data.p:ℝ)*(1-Q x)-k x b) / ChordForm.delta)
def R (x b : ℝ) := ChordForm.wallF x * df x +
  (ChordForm.dzCoeff (Q x) (K x) (ChordForm.wallU x) (ChordForm.wallW x) -
    ChordForm.dzCoeff (Q x) (k x b) (u x b) (w x b)) * (-2*x)

theorem left_sub : left ⊆ domain :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem right_sub : right ⊆ domain :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem left_lt {a b : ℝ} (ha : a ∈ left) (hb : b ∈ right) : a < b := by
  linarith only [ha.2,hb.1]

end
end MidChord
