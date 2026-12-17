import Quartic75.Exterior.PKFiftyOne
import Quartic75.Exterior.EAImages
import Quartic75.Exterior.ARCertified

/-! # Fifty-seven distinct hyperbolic cycle images of the fixed rational quartic -/
namespace RingChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false

theorem fifty_seven_images :
    ∃ v : Annular75.Index 6 1 → Set Plane, Function.Injective v ∧
      ∀ i, Annular75.Image LowChord.allWindows PKChord.lowerWindows PKChord.upperWindows allWindows i (v i) :=
  Annular75.images_of_windows LowChord.allWindows PKChord.lowerWindows PKChord.upperWindows allWindows

theorem fifty_seven : (57 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Annular75.count_of_windows LowChord.allWindows PKChord.lowerWindows PKChord.upperWindows allWindows

#print axioms fifty_seven_images
#print axioms fifty_seven
end
end RingChord

