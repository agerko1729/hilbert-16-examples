import Quartic75.Low.LOSlope
import Quartic75.Low.LOLabel
import Quartic75.Low.LORH

/-! # Ordered combinations of the central windows -/
namespace LowChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false

variable (e : LateChord.Cert.AllEvidence) (q : DeepChord.Bracket) (w : WallBounds)

def cover : Center75.WindowData 11 :=
  windows e q id strictMono_id (brackets w RH.bounds)

include e q w

theorem forty_four_images_of_bounds :
    ∃ v : Center75.Index 11 → Set Plane, Function.Injective v ∧
      ∀ i, Center75.Image (cover e q w) i (v i) :=
  Center75.images_of_windows (cover e q w)

theorem forty_four_of_bounds : (44 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Center75.count_of_windows (cover e q w)

#print axioms forty_four_of_bounds
end
end LowChord

