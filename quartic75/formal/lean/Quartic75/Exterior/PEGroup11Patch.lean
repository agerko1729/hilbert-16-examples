import Quartic75.Exterior.PEBatch11Patch0
import Quartic75.Exterior.PEBatch11Patch1
import Quartic75.Exterior.PEBatch11Patch2
import Quartic75.Exterior.PEBatch11Patch3
import Quartic75.Exterior.PEBatch11Patch4
import Quartic75.Exterior.PEBatch11Patch5
import Quartic75.Exterior.PEBatch11Patch6
import Quartic75.Exterior.PEBatch11Patch7
import Quartic75.Exterior.PEBatch11Patch8
import Quartic75.Exterior.PEBatch11Patch9
import Quartic75.Exterior.PEBatch11Patch10
import Quartic75.Exterior.PEBatch11Patch11
import Quartic75.Exterior.PEBatch11Patch12

/-! # Patch integral at probe 11 -/

namespace PeakEarly.Cert.P11
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def patchEnd : ℤ := 0
def patchSum : ℤ := (23004202942146003004213982962916793335312075926408709868035054584427114979713518820050846068697731126162109434468315459502911*2^795)

theorem patchBound : Verify.Sum (curve .patch F0 (val a0)) (val patchEnd) (val patchSum) := by
  have ht := (join (join (join checkpatch0 (join checkpatch1 checkpatch2)) (join checkpatch3 (join checkpatch4 checkpatch5))) (join (join checkpatch6 (join checkpatch7 checkpatch8)) (join (join checkpatch9 checkpatch10) (join checkpatch11 checkpatch12))))
  have h : Sum (curve .patch F0 (val a0)) 50 0 Dyadic.S
      (4325763892344022482218539154265621684545632801924261516148410341185464460698592397803715200985676112113030833749554654584654635*2^780) patchEnd patchSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P11
