import Quartic75.Exterior.PKData
import Quartic75.Late.LLWallPanel

/-! # Pointwise residuals on the cubic interpolation between turns -/
namespace PKChord
noncomputable section
open Quartic75
open Dyadic.ChordForm (delta H₁ H₂)
set_option autoImplicit false

def M (sym : Bool) (z u w : ℝ) :=
  if sym then 2*(H₂ z*u) else H₂ z*u + H₁ z*w

structure Residual (l a₀ tol : ℝ) (sym : Bool) (s d j v w r : ℝ) : Prop where
  v_pos : 0 ≤ v
  w_pos : 0 ≤ w
  v_res : |j*(delta*(t s)^2*v^2 - q*(1-zz (b l) a₀ s)+1)+tau l| ≤ tol
  w_res : |j*(delta*w^2-1+p-p*zz (b l) a₀ s)-tau l| ≤ tol
  r_res : |(zz (b l) a₀ s)^2*r -
    6*d*(b l-a₀)*t s*j*M sym (zz (b l) a₀ s) (t s*v) w| ≤ tol

end
end PKChord
