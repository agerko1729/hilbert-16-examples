import Quartic75.Full.FOJoinCount
import Quartic75.Full.FOComplete
import Quartic75.Exterior.PEFiftyNine

/-!
# Seventy-five pairwise disjoint hyperbolic cycles of the fixed quartic

The first statement retains the specific region and window of every
image. The second uses a single numerical index and asserts pointwise
disjointness. The cardinality bounds do not assert that the list of
cycles is exhaustive.
-/
namespace Full75
open Quartic75 Dynamics
set_option autoImplicit false

theorem seventy_five_images :
    ∃ v : Index → Set Plane, Function.Injective v ∧
      ∀ i, AllImages LowChord.allWindows PeakEarly.lowerWindows PKChord.upperWindows
        RingChord.allWindows i (v i) :=
  images_of_claim PeakEarly.fifty_nine_images complete

theorem seventy_five_disjoint :
    ∃ v : Fin 75 → Set Plane, Function.Injective v ∧ (∀ i, v i ∈ hyperbolicCycles field) ∧
      ∀ i j, i ≠ j → Disjoint (v i) (v j) := by
  obtain ⟨_,hv,hm⟩ := seventy_five_images
  exact disjoint_of_images hv hm

theorem seventy_five : (75 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨_,hv,hm,_⟩ := seventy_five_disjoint
  exact count_disjoint hv hm

theorem seventy_five_cycles : (75 : ℕ∞) ≤ (cycles field).encard :=
  forget_hyperbolicity seventy_five

#print axioms seventy_five_cycles
end Full75
