import Quartic75.Low.RCStable
import Quartic75.Low.RCTail
import Quartic75.Low.RCFormulaBase

/-! # Coordinates for a single moment panel -/
namespace EllipseRef
noncomputable section
set_option autoImplicit false

def mid (i j : ℤ) : ℝ := ((i:ℝ)+j)/64
def step (i j : ℤ) : ℝ := ((j:ℝ)-i)/64
def T (i j : ℤ) (t : ℝ) := mid i j + step i j*t
def Q (C R t : ℝ) := C + (R-C)*t^2
def FF (α C R t : ℝ) := (S:ℝ)*(Q C R t)^α
def u (C R : ℝ) (i j : ℤ) := 2*(R-C)*mid i j*step i j / Q C R (mid i j)
def v (C R : ℝ) (i j : ℤ) := (R-C)*(step i j)^2 / Q C R (mid i j)

theorem T_lo (i j : ℤ) : T i j (-1) = (i:ℝ)/32 := by unfold T mid step; ring
theorem T_hi (i j : ℤ) : T i j 1 = (j:ℝ)/32 := by unfold T mid step; ring

structure Good (α C R : ℝ) (i j : ℤ) : Prop where
  anti : (R-C)*step i j ≤ 0
  alpha : 0 < α
  C : 1/100 ≤ C ∧ C ≤ 1
  R : 1/100 ≤ R ∧ R ≤ 1
  i : 0 ≤ i ∧ i ≤ 32
  j : 0 ≤ j ∧ j ≤ 32

end
end EllipseRef
