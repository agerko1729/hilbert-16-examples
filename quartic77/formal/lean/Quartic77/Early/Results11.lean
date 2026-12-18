import Quartic77.Early.Batch11Low0
import Quartic77.Early.Batch11Base0
import Quartic77.Early.Batch11Base1
import Quartic77.Early.Batch11Patch0
import Quartic77.Early.Batch11Patch1
import Quartic77.Early.Batch11Patch2
import Quartic77.Early.Batch11Patch3
import Quartic77.Early.Batch11Patch4
import Quartic77.Early.Batch11Wall0
import Quartic77.Early.Totals

namespace Early77.Cert.P11
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem lowOK (hl : l F0 = val l0) :
    Verify.Sum (curve .low F0 (val a0)) (val lowFinal) (val lowTotal) := by
  have h := (checklow0 hl)
  have hh : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S (49350355585262369081089748068705618030755841159450906059857380889290650112747638711971735619000983278219051197282872443474805695*2^778) lowFinal lowTotal :=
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
  have hh : Sum (curve .patch F0 (val a0)) 60 0 Dyadic.S (41433309544427751749787495021723718059913941061091743572256555842393366695187873261388763513715914545260481477233228932533514131*2^777) patchFinal patchTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem wallOK (hl : l F0 = val l0) :
    Verify.Sum (curve .wall F0 (val a0)) (val wallFinal) (val wallTotal) := by
  have h := (checkwall0 hl)
  have hh : Sum (curve .wall F0 (val a0)) 5 0 Dyadic.S Dyadic.S wallFinal wallTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

end Early77.Cert.P11
