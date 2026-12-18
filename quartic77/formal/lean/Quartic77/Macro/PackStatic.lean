import Quartic77.Macro.ArcNumbers
import Quartic77.Macro.TurnBoxes

/-! # Relating the rounded coefficients to the fixed field -/
namespace Low77.Packed
open Low77.Fine
set_option autoImplicit false

def encloses (b : Dyadic.Box) (k e : ℤ) : Prop :=
  (k-e)*Dyadic.S ≤ b.lo*S ∧ b.hi*S ≤ (k+e)*Dyadic.S deriving Decidable

theorem encloses_fit {b : Dyadic.Box} {k e : ℤ} {t x : ℝ}
    (h : Fit b x) (hu : encloses b k e) : Model.Fits t (Model.literal k e) x := by
  have hi := h.range (k-e) (k+e) S ⟨Model.Sp,hu⟩
  rw [div_le_iff₀ Model.Sr,le_div_iff₀ Model.Sr,Int.cast_add,Int.cast_sub] at hi
  apply Model.Fits.literal
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2]

namespace Data

set_option maxRecDepth 32768
theorem w_fit (t : ℝ) : w.Fit t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    cases i
    · exact encloses_fit pF (by decide +kernel)
    · exact encloses_fit qF (by decide +kernel)
  · intro i
    cases i
    · exact encloses_fit (oneF.div pF (by decide +kernel)) (by decide +kernel)
    · exact encloses_fit (oneF.div qF (by decide +kernel)) (by decide +kernel)
  · exact encloses_fit (oneF.div (qF.sub pF) (by decide +kernel)) (by decide +kernel)
  · intro i
    cases i
    · exact encloses_fit a0F (by decide +kernel)
    · exact encloses_fit a3F (by decide +kernel)
  · intro i
    cases i
    · exact encloses_fit a1F (by decide +kernel)
    · exact encloses_fit a4F (by decide +kernel)
  · intro i
    cases i
    · exact encloses_fit (a2F.add betaf) (by decide +kernel)
    · exact encloses_fit (a5F.add betat) (by decide +kernel)
end Data
end Low77.Packed
