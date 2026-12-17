import Quartic75.Late.LLCount
import Quartic75.Late.LLResult10
import Quartic75.Late.LLResult11
import Quartic75.Late.LLResult20
import Quartic75.Late.LLResult21
import Quartic75.Late.LLResult30
import Quartic75.Late.LLResult31
import Quartic75.Late.LLResult40
import Quartic75.Late.LLResult41
import Quartic75.Late.LLResult50
import Quartic75.Late.LLResult51

/-! # Thirty-four distinct hyperbolic cycles of the fixed rational quartic -/

namespace LateChord
open Quartic75 Dynamics

theorem Cert.complete : Cert.AllEvidence :=
  ⟨Cert.P10.evidence, Cert.P11.evidence, Cert.P20.evidence, Cert.P21.evidence,
    Cert.P30.evidence, Cert.P31.evidence, Cert.P40.evidence, Cert.P41.evidence,
    Cert.P50.evidence, Cert.P51.evidence⟩

theorem thirty_four_images :
    ∃ w : Center75.Index 6 → Set Plane, Function.Injective w ∧
      ∀ i, Center75.Image Cert.complete.windows i (w i) :=
  thirty_four_images_of_evidence Cert.complete

theorem thirty_four : (34 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  thirty_four_of_evidence Cert.complete

#print axioms thirty_four_images
#print axioms thirty_four
end LateChord

