import Quartic75.Exterior.EPTile
import Quartic75.Flow.LMFormBase

/-! # Signed peak tests in the Q coordinate -/
namespace Peak75.Nominal
open Quartic75 Dyadic
open ChordForm (wallU wallW wallPsi primitive delta H₁ H₂)
noncomputable section
set_option autoImplicit false

abbrev Q := Contact.Q
abbrev Kcut := Contact.K
def kAt (F z : ℝ) := Real.exp (Chart.m*(F-Real.log z))
def uAbs (F z : ℝ) := Real.sqrt ((q*(1-z)-1-kAt F z)/delta)
def wAbs (F z : ℝ) := Real.sqrt ((1-p+p*z+kAt F z)/delta)
def uD (F z : ℝ) := H₂ z*uAbs F z/(z^2*kAt F z)
def wD (F z : ℝ) := H₁ z*wAbs F z/(z^2*kAt F z)
def base (u w : ℝ) := primitive u w - (Data.g:ℝ)*Chart.m/Aux.Q u w
def wallBase (x : ℝ) := base (wallU x) (wallW x)

def upper (F a b : ℝ) := -2 * (∫ z in a..b, uD F z)

def lower (F a b l r : ℝ) :=
  (∫ t in l..r, wallPsi t) + wallBase l - wallBase r +
  (∫ z in a..b, uD F z) + (∫ z in Q r..b, uD F z) +
  (∫ z in a..Q l, uD F z) + (∫ z in Q l..Q r, wD F z)

structure Turns (F a b : ℝ) : Prop where
  pos : 0 < a
  order : a < b
  lo : q*(1-a)-1 = kAt F a
  hi : q*(1-b)-1 = kAt F b

structure Contacts (F l r : ℝ) : Prop where
  order : l < r
  neg : r < 0
  left : 0 < Q l ∧ Kcut l < 0
  right : 0 < Q r ∧ Kcut r < 0
  lo : Contact.height l = F
  hi : Contact.height r = F

def turns (F : ℝ) : ℝ × ℝ := Classical.epsilon (fun t : ℝ × ℝ => Turns F t.1 t.2)
def contacts (F : ℝ) : ℝ × ℝ := Classical.epsilon (fun t : ℝ × ℝ => Contacts F t.1 t.2)

def test (j : Bool) (h : ℝ) :=
  let F := F0-h
  if j then upper F (turns F).1 (turns F).2
  else lower F (turns F).1 (turns F).2 (contacts F).1 (contacts F).2

theorem kAt_pos (F z : ℝ) : 0 < kAt F z := Real.exp_pos _

end
end Peak75.Nominal

