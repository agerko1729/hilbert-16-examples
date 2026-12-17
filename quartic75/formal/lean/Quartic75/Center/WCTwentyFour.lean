import Quartic75.Center.WCRelabel
import Quartic75.Center.WCSigns

/-! # Twenty-four distinct hyperbolic cycle images of the fixed rational quartic -/

namespace Center75
open Quartic75 Dynamics

theorem twenty_four_images :
    ∃ w : Index 1 → Set Plane, Function.Injective w ∧
      ∀ i, Image WideChord.bracket.toWindows i (w i) :=
  images_of_windows WideChord.bracket.toWindows

theorem twenty_four : (24 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  twenty_four_of_bracket WideChord.bracket

#print axioms twenty_four_images
#print axioms twenty_four
end Center75

