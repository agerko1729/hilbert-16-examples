import Quartic77.Early.Batch10Low0
import Quartic77.Early.Batch10Base0
import Quartic77.Early.Batch10Base1
import Quartic77.Early.Batch10Patch0
import Quartic77.Early.Batch10Patch1
import Quartic77.Early.Batch10Patch2
import Quartic77.Early.Batch10Patch3
import Quartic77.Early.Batch10Patch4
import Quartic77.Early.Batch10Wall0
import Quartic77.Early.Totals

namespace Early77.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem lowOK (hl : l F0 = val l0) :
    Verify.Sum (curve .low F0 (val a0)) (val lowFinal) (val lowTotal) := by
  have h := (checklow0 hl)
  have hh : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S (98700711170524738162179496137411236061816227796126618168384160762310900705051710025722634842106346093892711290073672951457850059*2^777) lowFinal lowTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem baseOK (hl : l F0 = val l0) :
    Verify.Sum (curve .base F0 (val a0)) (val baseFinal) (val baseTotal) := by
  have h := (join (checkbase0 hl) (checkbase1 hl))
  have hh : Sum (curve .base F0 (val a0)) 13 0 Dyadic.S Dyadic.S baseFinal baseTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem patchOK (hl : l F0 = val l0) :
    Verify.Sum (curve .patch F0 (val a0)) (val patchFinal) (val patchTotal) := by
  have h := (join (join (checkpatch0 hl) (checkpatch1 hl)) (join (checkpatch2 hl) (join (checkpatch3 hl) (checkpatch4 hl))))
  have hh : Sum (curve .patch F0 (val a0)) 60 0 Dyadic.S (41433309544427751749787495021723718060015560623717318391607324250570490384495965476071409503374829194710468891896588964238926555*2^777) patchFinal patchTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem wallOK (hl : l F0 = val l0) :
    Verify.Sum (curve .wall F0 (val a0)) (val wallFinal) (val wallTotal) := by
  have h := (checkwall0 hl)
  have hh : Sum (curve .wall F0 (val a0)) 5 0 Dyadic.S Dyadic.S wallFinal wallTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

end Early77.Cert.P10
