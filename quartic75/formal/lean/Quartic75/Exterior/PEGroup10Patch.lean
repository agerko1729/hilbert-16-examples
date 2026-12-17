import Quartic75.Exterior.PEBatch10Patch0
import Quartic75.Exterior.PEBatch10Patch1
import Quartic75.Exterior.PEBatch10Patch2
import Quartic75.Exterior.PEBatch10Patch3
import Quartic75.Exterior.PEBatch10Patch4
import Quartic75.Exterior.PEBatch10Patch5
import Quartic75.Exterior.PEBatch10Patch6
import Quartic75.Exterior.PEBatch10Patch7
import Quartic75.Exterior.PEBatch10Patch8
import Quartic75.Exterior.PEBatch10Patch9
import Quartic75.Exterior.PEBatch10Patch10
import Quartic75.Exterior.PEBatch10Patch11
import Quartic75.Exterior.PEBatch10Patch12

/-! # Patch integral at probe 10 -/

namespace PeakEarly.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def patchEnd : ℤ := 0
def patchSum : ℤ := (23004202942146003004213982962916793335335519496701612447370709700184548434961193572273643404044422389930286457355371959315665*2^795)

theorem patchBound : Verify.Sum (curve .patch F0 (val a0)) (val patchEnd) (val patchSum) := by
  have ht := (join (join (join checkpatch0 (join checkpatch1 checkpatch2)) (join checkpatch3 (join checkpatch4 checkpatch5))) (join (join checkpatch6 (join checkpatch7 checkpatch8)) (join (join checkpatch9 checkpatch10) (join checkpatch11 checkpatch12))))
  have h : Sum (curve .patch F0 (val a0)) 50 0 Dyadic.S
      (17303055569376089928874156617062486738192954525571847141551889926171799392346279916972679047174427431288353250542428296705351223*2^778) patchEnd patchSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P10
