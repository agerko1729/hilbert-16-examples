import Quartic75.Deep.DPCount
import Quartic75.Late.LLThirtyFour
import Quartic75.Deep.DPResult10
import Quartic75.Deep.DPResult11

/-! # Thirty-six distinct hyperbolic cycles of the fixed rational quartic -/

namespace DeepChord
open Quartic75 Dynamics

noncomputable def allWindows : Center75.WindowData 7 :=
  windows LateChord.Cert.complete (Cert.Pair1.bracket Cert.P10.evidence Cert.P11.evidence)

theorem thirty_six_images :
    ∃ w : Center75.Index 7 → Set Plane, Function.Injective w ∧
      ∀ i, Center75.Image allWindows i (w i) :=
  thirty_six_images_of_evidence LateChord.Cert.complete Cert.P10.evidence Cert.P11.evidence

theorem thirty_six : (36 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  thirty_six_of_evidence LateChord.Cert.complete Cert.P10.evidence Cert.P11.evidence

#print axioms thirty_six_images
#print axioms thirty_six
end DeepChord

