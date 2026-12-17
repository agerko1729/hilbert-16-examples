import Quartic75.Exterior.PEBatch01Patch0
import Quartic75.Exterior.PEBatch01Patch1
import Quartic75.Exterior.PEBatch01Patch2
import Quartic75.Exterior.PEBatch01Patch3
import Quartic75.Exterior.PEBatch01Patch4
import Quartic75.Exterior.PEBatch01Patch5
import Quartic75.Exterior.PEBatch01Patch6
import Quartic75.Exterior.PEBatch01Patch7
import Quartic75.Exterior.PEBatch01Patch8
import Quartic75.Exterior.PEBatch01Patch9
import Quartic75.Exterior.PEBatch01Patch10
import Quartic75.Exterior.PEBatch01Patch11
import Quartic75.Exterior.PEBatch01Patch12
import Quartic75.Exterior.PEBatch01Patch13
import Quartic75.Exterior.PEBatch01Patch14
import Quartic75.Exterior.PEBatch01Patch15
import Quartic75.Exterior.PEBatch01Patch16

/-! # Patch integral at probe 01 -/

namespace PeakEarly.Cert.P01
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def patchEnd : ℤ := 0
def patchSum : ℤ := (253168203519337189931032525053997694240432571309860700710343340690299574483960696426175089800576515800448526975131280627154007*2^795)

theorem patchBound : Verify.Sum (curve .patch F0 (val a0)) (val patchEnd) (val patchSum) := by
  have ht := (join (join (join (join checkpatch0 checkpatch1) (join checkpatch2 checkpatch3)) (join (join checkpatch4 checkpatch5) (join checkpatch6 checkpatch7))) (join (join (join checkpatch8 checkpatch9) (join checkpatch10 checkpatch11)) (join (join checkpatch12 checkpatch13) (join checkpatch14 (join checkpatch15 checkpatch16)))))
  have h : Sum (curve .patch F0 (val a0)) 67 0 Dyadic.S
      (2469731183959098718270486094853606235874252297329431397457848384894082584427275267637438609752092369750948812719629056416281975*2^782) patchEnd patchSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P01
