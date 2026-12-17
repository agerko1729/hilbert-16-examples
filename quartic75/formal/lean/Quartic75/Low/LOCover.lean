import Quartic75.Low.LOCoverBase
import Quartic75.Low.LOWall
import Quartic75.Low.LOShift

/-! # Certified low brackets and their combination with the earlier windows -/
namespace LowChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false

theorem wallBounds : WallBounds where
  cut := cut_bounds
  value := shift_bounds
  slope := slope_bounds

theorem certified (j : Fin 4) : Bracket j := brackets wallBounds RH.bounds j

variable (e : LateChord.Cert.AllEvidence) (a : DeepChord.Cert.P10.Evidence)
  (b : DeepChord.Cert.P11.Evidence)

def certifiedWindows : Center75.WindowData 11 :=
  cover e (DeepChord.Cert.Pair1.bracket a b) wallBounds

include e a b

theorem forty_four_images_of_evidence :
    ∃ v : Center75.Index 11 → Set Plane, Function.Injective v ∧
      ∀ i, Center75.Image (certifiedWindows e a b) i (v i) :=
  Center75.images_of_windows (certifiedWindows e a b)

theorem forty_four_of_evidence : (44 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Center75.count_of_windows (certifiedWindows e a b)

#print axioms certified
#print axioms forty_four_of_evidence
end
end LowChord

