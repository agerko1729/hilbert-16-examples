import Quartic75.Exterior.EPPolarBase

/-! # Pullback of the perturbing one-form to a peak and its angular chart -/
namespace Peak75
noncomputable section
open Real
set_option autoImplicit false

def Wv (j : Bool) := d1 (W j)
def Wu (j : Bool) := d2 (W j)

def P (j b : Bool) (v u : ℝ) :=
  theta b (point j v u).1 (point j v u).2 (e * Wv j v u) (c * Wv j v u)
def T (j b : Bool) (v u : ℝ) :=
  theta b (point j v u).1 (point j v u).2 (c + e * Wu j v u) (-e + c * Wu j v u)

def rad (j b : Bool) (s r : ℝ) :=
  P j b (V s r) (X j b s r) * cos s + T j b (V s r) (X j b s r) * Xr j b s r
def ang (j b : Bool) (s r : ℝ) :=
  P j b (V s r) (X j b s r) * (-r*sin s) + T j b (V s r) (X j b s r) * Xs j b s r

def Denom (j b : Bool) (s r : ℝ) := d2 (A j b) s r + rate b * rad j b s r
def Num (j b : Bool) (s r : ℝ) := rad j b s r * d1 (A j b) s r - ang j b s r * d2 (A j b) s r
def H (j b : Bool) (s h : ℝ) := Num j b s (R j b s h) / Denom j b s (R j b s h)
end
end Peak75
