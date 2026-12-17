import Quartic77.Flow.CCScalarBase
import Quartic77.Flow.CCNominalContacts
import Quartic77.Return

namespace Center77
open Set Quartic77.Return
noncomputable section

/-- This input describes only the single limiting contour integral.
No hypothesis on the finite returns or on periodic solutions occurs. -/
structure SignedWindows (n : ℕ) where
  window : Fin n → Window
  inside : ∀ i, (window i).closed ⊆ Scalar.launch
  separate : ∀ i j, i ≠ j → Disjoint (window i).inside (window j).inside
  signs : ∀ i, Nominal.test (window i).left * Nominal.test (window i).right < 0
  left : ∀ i, 1/G < |Nominal.test (window i).left|
  right : ∀ i, 1/G < |Nominal.test (window i).right|
  simple : ∀ i h, h ∈ (window i).inside →
    |Nominal.test h| ≤ 1/G → 1/G < |deriv Nominal.test h|

end
end Center77
