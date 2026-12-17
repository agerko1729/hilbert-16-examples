import Quartic75.Exterior.EPData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The angular peak chart -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

theorem A_period (j b : Bool) (s r : ℝ) : A j b (s+2*Real.pi) r = A j b s r := by
  simp only [A,X,V,Y,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem R_period {j b : Bool} {s h : ℝ} (_hh : h ∈ Ioo (4/10^6:ℝ) (hi j)) :
    R j b (s+2*Real.pi) h = R j b s h := by
  simp only [R,A_period]

def Uv (j b : Bool) (y : ℝ) := if j then 0 else z b y-1
def Uy (j b : Bool) (v y : ℝ) := if j then -1 else (v-u0)*(deriv (stretch b) y/stretch b 1)
def depthY (j b : Bool) (y : ℝ) := if j then 0 else deriv (stretch b) y - (3*y^2+ep b)
def Xr (j b : Bool) (s r : ℝ) :=
  Uv j b (Y s r)*Real.cos s + Uy j b (V s r) (Y s r)*Real.sin s
def Xs (j b : Bool) (s r : ℝ) :=
  Uv j b (Y s r)*(-r*Real.sin s) + Uy j b (V s r) (Y s r)*(r*Real.cos s)

structure Shape.Est : Prop where
  continuous : ∀ j b, Continuous (uncurry (A j b))
  smooth : ∀ {j b s r}, tile j (V s r) (X j b s r) → ContDiffAt ℝ 2 (uncurry (A j b)) (s,r)
  A_tile : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j → tile j (V s r) (X j b s r)
  A_tile' : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    ∀ b' : Bool, tile j (V s r) (X j b' s r)
  A_lower : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ∈ Icc (3/10^6:ℝ) (hi j) →
    1/10^7 ≤ d2 (A j b) s r
  A_close : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    |A j true s r - A j false s r| ≤ G^25*tiny
  A_deriv_close : ∀ {j b s r}, r ∈ Icc (1/10^6:ℝ) 6 → A j b s r ≤ hi j →
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^25*tiny
  A_bottom : ∀ j b s, A j b s (1/10^6) < 3/10^6
  A_top : ∀ j b s, hi j < A j b s 6

end
end Peak75
