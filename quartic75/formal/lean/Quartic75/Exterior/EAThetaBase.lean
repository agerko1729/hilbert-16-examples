import Quartic75.Exterior.EAPolarBase

/-! # The regular one-form in coordinates on either exterior half-annulus -/
namespace Annular75
noncomputable section
open Real
set_option autoImplicit false

def xCoord (j : Bool) (w u : ℝ) := (point j w u).1
def yCoord (j : Bool) (w u : ℝ) := (point j w u).2

def P (j b : Bool) (w u : ℝ) :=
  theta b (xCoord j w u) (yCoord j w u) (d1 (xCoord j) w u) (d1 (yCoord j) w u)
def T (j b : Bool) (w u : ℝ) :=
  theta b (xCoord j w u) (yCoord j w u) (d2 (xCoord j) w u) (d2 (yCoord j) w u)

def rad (j b : Bool) (s r : ℝ) :=
  P j b (V s r) (X j b s r) * (-cos s) + T j b (V s r) (X j b s r) * Xr j b s r
def ang (j b : Bool) (s r : ℝ) :=
  P j b (V s r) (X j b s r) * (r*sin s) + T j b (V s r) (X j b s r) * Xs j b s r

def Denom (j b : Bool) (s r : ℝ) := d2 (A j b) s r + rate b * rad j b s r
def Num (j b : Bool) (s r : ℝ) := rad j b s r * d1 (A j b) s r - ang j b s r * d2 (A j b) s r
def H (j b : Bool) (s h : ℝ) := Num j b s (R j b s h) / Denom j b s (R j b s h)
end
end Annular75
