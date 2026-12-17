import Quartic75.Center.WCVerifyBase
import Quartic75.Center.WCPackedBase

/-! # Accelerated evaluations with the same coefficients and error bounds -/
namespace WideChord.Check
open MidChord.Poly
open MidChord.Poly.Model hiding p
open MidChord.Check (one sq hpoly)
open MidChord.Input (p q a0 a1 a2 a3 a4 a5)
set_option autoImplicit false

namespace ArcData
def testU (s : ArcData) :=
  (q-p)*fast (exactP s.u) (exactP s.u) - (q*(one-affine s.l s.r)-one+exactP s.k)
def testW (s : ArcData) :=
  (q-p)*fast (exactP s.w) (exactP s.w) - (one-p*(one-affine s.l s.r)-exactP s.k)
def testR (s : ArcData) :=
  let z := affine s.l s.r
  fast (sq z * exactP s.k) (exactP (diff s.prim)) -
    width s.l s.r * (hpoly a3 a4 a5 z * exactP s.u - hpoly a0 a1 a2 z * exactP s.w)

theorem U_eq (s : ArcData) : s.squareU = s.testU := by rw [testU, fast_eq]; rfl
theorem W_eq (s : ArcData) : s.squareW = s.testW := by rw [testW, fast_eq]; rfl
theorem R_eq (s : ArcData) : s.density = s.testR := by
  simp only [testR,density,fast_eq]

end ArcData
end WideChord.Check
