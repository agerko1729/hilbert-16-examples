import Quartic75.Exterior.EAData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The annular angular chart and the radial inverse -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

theorem A_period (j b : Bool) (s r : ℝ) : A j b (s+2*Real.pi) r = A j b s r := by
  simp only [A,X,V,Y,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem R_period {j b : Bool} {s h : ℝ} (_hh : h ∈ Ioo (57/10:ℝ) (hi j)) :
    R j b (s+2*Real.pi) h = R j b s h := by
  simp only [R,A_period]

def plusY (b : Bool) (v : ℝ) := deriv (stretch b) (1+v)
def minusY (b : Bool) (v : ℝ) := -deriv (stretch b) (1-v)
def fanY (b : Bool) (v : ℝ) :=
  2*(plusY b v * minus b v - plus b v * minusY b v)/(plus b v+minus b v)^2
def depthY (b : Bool) (v : ℝ) :=
  plusY b v+minusY b v-12*v + 2*ep b*(plusY b v+minusY b v)/(plus b v+minus b v)
def Xr (_j b : Bool) (s r : ℝ) := fanY b (Y s r)*Real.sin s
def Xs (_j b : Bool) (s r : ℝ) := fanY b (Y s r)*(r*Real.cos s)

structure Shape.Est : Prop where
  continuous : ∀ j b, Continuous (uncurry (A j b))
  smooth : ∀ {j b s r}, tile j (V s r) (X j b s r) → ContDiffAt ℝ 2 (uncurry (A j b)) (s,r)
  A_tile : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j → tile j (V s r) (X j b s r)
  A_tile' : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    ∀ b' : Bool, tile j (V s r) (X j b' s r)
  A_lower : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ∈ Icc (565/100:ℝ) (hi j) →
    1/10^7 ≤ d2 (A j b) s r
  A_close : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    |A j true s r - A j false s r| ≤ G^25*tiny
  A_deriv_close : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^25*tiny
  A_bottom : ∀ j b s, A j b s (1/10^6) < 565/100
  A_top : ∀ j b s, hi j < A j b s 6

end
end Annular75
