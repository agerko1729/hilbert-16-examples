import Quartic75.Exterior.PKCount
import Quartic75.Exterior.PKAnalysis
import Quartic75.Low.LOFortyFour
import Quartic75.Exterior.PKResult00
import Quartic75.Exterior.PKResult01
import Quartic75.Exterior.PKResult10
import Quartic75.Exterior.PKResult11
import Quartic75.Exterior.PKResult20
import Quartic75.Exterior.PKResult21
import Quartic75.Exterior.PKResult30
import Quartic75.Exterior.PKResult31
import Quartic75.Exterior.PKResult40
import Quartic75.Exterior.PKResult41
import Quartic75.Exterior.PKResult50
import Quartic75.Exterior.PKResult51
import Quartic75.Exterior.PKResult60
import Quartic75.Exterior.PKResult61

/-! # Fifty-one distinct hyperbolic cycle images of the fixed rational quartic -/
namespace PKChord
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false

theorem Cert.complete : Cert.AllEvidence :=
  ⟨Cert.P00.evidence,Cert.P01.evidence,
   Cert.P10.evidence,Cert.P11.evidence,
   Cert.P20.evidence,Cert.P21.evidence,
   Cert.P30.evidence,Cert.P31.evidence,
   Cert.P40.evidence,Cert.P41.evidence,
   Cert.P50.evidence,Cert.P51.evidence,
   Cert.P60.evidence,Cert.P61.evidence⟩

def lowerWindows := Cert.complete.lower analysis
def upperWindows := Cert.complete.upper analysis

theorem fifty_one_images :
    ∃ v : Peak75.Index 6 1 → Set Plane, Function.Injective v ∧
      ∀ i, Peak75.Image LowChord.allWindows lowerWindows upperWindows i (v i) :=
  fifty_one_images_of_evidence LowChord.allWindows analysis Cert.complete

theorem fifty_one : (51 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  fifty_one_of_evidence LowChord.allWindows analysis Cert.complete

#print axioms fifty_one_images
#print axioms fifty_one
end
end PKChord

