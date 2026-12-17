import Quartic75.Exterior.PEBatch00Patch0
import Quartic75.Exterior.PEBatch00Patch1
import Quartic75.Exterior.PEBatch00Patch2
import Quartic75.Exterior.PEBatch00Patch3
import Quartic75.Exterior.PEBatch00Patch4
import Quartic75.Exterior.PEBatch00Patch5
import Quartic75.Exterior.PEBatch00Patch6
import Quartic75.Exterior.PEBatch00Patch7
import Quartic75.Exterior.PEBatch00Patch8
import Quartic75.Exterior.PEBatch00Patch9
import Quartic75.Exterior.PEBatch00Patch10
import Quartic75.Exterior.PEBatch00Patch11
import Quartic75.Exterior.PEBatch00Patch12
import Quartic75.Exterior.PEBatch00Patch13
import Quartic75.Exterior.PEBatch00Patch14
import Quartic75.Exterior.PEBatch00Patch15
import Quartic75.Exterior.PEBatch00Patch16

/-! # Patch integral at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def patchEnd : ℤ := 0
def patchSum : ℤ := (253168203519337189931032525053997694241274686820469128328774313747065210511002781581826427588981980775237669307107400714603905*2^795)

theorem patchBound : Verify.Sum (curve .patch F0 (val a0)) (val patchEnd) (val patchSum) := by
  have ht := (join (join (join (join checkpatch0 checkpatch1) (join checkpatch2 checkpatch3)) (join (join checkpatch4 checkpatch5) (join checkpatch6 checkpatch7))) (join (join (join checkpatch8 checkpatch9) (join checkpatch10 checkpatch11)) (join (join checkpatch12 checkpatch13) (join checkpatch14 (join checkpatch15 checkpatch16)))))
  have h : Sum (curve .patch F0 (val a0)) 67 0 Dyadic.S
      (39515698943345579492327777517657699774002426591342347899049433836948133254385170775964461026850000368968395226163213253532430073*2^778) patchEnd patchSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P00
