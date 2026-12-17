import Quartic75.Exterior.ARFiftySeven
import Quartic75.Exterior.PECount
import Quartic75.Exterior.PEResult00
import Quartic75.Exterior.PEResult01
import Quartic75.Exterior.PEResult10
import Quartic75.Exterior.PEResult11

/-! # Fifty-nine distinct hyperbolic cycle images of the fixed rational quartic -/
namespace PeakEarly
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false

theorem Cert.complete : Cert.AllEvidence :=
  ⟨Cert.P00.signed,Cert.P01.signed,Cert.P10.signed,Cert.P11.signed⟩

def lowerWindows := Cert.complete.lower PKChord.Cert.complete

theorem fifty_nine_images :
    ∃ v : Annular75.Index 8 1 → Set Plane, Function.Injective v ∧
      ∀ i, Annular75.Image LowChord.allWindows lowerWindows PKChord.upperWindows RingChord.allWindows i (v i) :=
  fifty_nine_images_of_evidence LowChord.allWindows PKChord.Cert.complete Cert.complete

theorem fifty_nine : (59 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  fifty_nine_of_evidence LowChord.allWindows PKChord.Cert.complete Cert.complete

#print axioms fifty_nine_images
#print axioms fifty_nine
end
end PeakEarly

