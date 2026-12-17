import Quartic75.Deep.DPLabel
import Quartic75.Deep.DPPairs

/-! # The count from signed endpoint evaluations on both ranges -/

namespace DeepChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false

variable (e : LateChord.Cert.AllEvidence) (a : Cert.P10.Evidence) (b : Cert.P11.Evidence)
include e a b

theorem thirty_six_images_of_evidence :
    ∃ w : Center75.Index 7 → Set Plane, Function.Injective w ∧
      ∀ i, Center75.Image (windows e (Cert.Pair1.bracket a b)) i (w i) :=
  Center75.images_of_windows (windows e (Cert.Pair1.bracket a b))

theorem thirty_six_of_evidence :
    (36 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  count_of_bracket e (Cert.Pair1.bracket a b)

#print axioms thirty_six_images_of_evidence
#print axioms thirty_six_of_evidence
end
end DeepChord

