import Quartic75.Exterior.EPNominalRoots
import Quartic75.Low.LOData

/-! # The two lower peak tests far from tangency -/

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

export Peak75 (p q c d e)
export Peak75.Nominal (Turns Contacts kAt uAbs wAbs uD wD)
export Dyadic.ChordForm (wallU wallW H₁ H₂ delta)
export LateChord (Q K Q' K' B R)
export EllipseRef (A L epX)
export LowChord (weight)

def h (F : ℝ) := Peak75.F0-F
def test (F : ℝ) := Peak75.Nominal.test false (h F)
def a (F : ℝ) := (Peak75.Nominal.turns F).1
def b (F : ℝ) := (Peak75.Nominal.turns F).2
def l (F : ℝ) := (Peak75.Nominal.contacts F).1
def r (F : ℝ) := (Peak75.Nominal.contacts F).2
def Z (F : ℝ) := Q (l F)
def Y (F : ℝ) := Q (r F)
def Yp := Q (epX true)
def Ym := Q (epX false)

def Window (F : ℝ) : Prop := 112/1000 ≤ Real.exp F ∧ Real.exp F ≤ 65/100

structure Good (F : ℝ) : Prop where
  turns : Turns F (a F) (b F)
  contacts : Contacts F (l F) (r F)
  small : 11/100 < a F
  lower : a F < Z F
  zl : Z F < 66/100
  yr : 919/1000 < Y F
  upper : Y F < b F
  left : -91/100 < l F ∧ l F < -5/10
  right : epX false - 1/10^85 < r F ∧ r F < epX false
  crest : A - 1/10^100 < b F ∧ b F < A

def ue (z : ℝ) := Real.sqrt ((q*(1-z)-1)/delta)
def we (z : ℝ) := Real.sqrt ((1-p+p*z)/delta)
def eU (z : ℝ) := z^(Chart.m-2:ℝ)*H₂ z*ue z
def eW (z : ℝ) := z^(Chart.m-2:ℝ)*H₁ z*we z
def eu (x : ℝ) := Q x ^ Chart.m * B x
def S (x : ℝ) := eu x + (∫ z in L..A, eU z) + (∫ z in Q x..A, eU z) + ∫ z in L..Q x, eW z
def Sp := eu (epX true) + (∫ z in L..Yp, eU z) - ∫ z in L..Yp, eW z

end
end PeakEarly
