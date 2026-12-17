import Quartic75.Medium.UNTwentyBrackets
import Quartic75.Medium.MCSigns

/-! # Twenty-two distinct hyperbolic cycle images of the fixed rational quartic -/

namespace Mid75
open Quartic75 Dynamics

theorem twenty_two_images :
    ∃ w : Index → Set Plane, Function.Injective w ∧
      ∀ i, Image MidChord.brackets.toWindows i (w i) :=
  images_of_windows MidChord.brackets.toWindows

theorem twenty_two : (22 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  twenty_two_of_brackets MidChord.brackets

#print axioms twenty_two_images
#print axioms twenty_two
end Mid75

