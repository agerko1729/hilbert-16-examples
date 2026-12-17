import Quartic77.Early.Batch21Low0
import Quartic77.Early.Batch21Base0
import Quartic77.Early.Batch21Base1
import Quartic77.Early.Batch21Patch0
import Quartic77.Early.Batch21Patch1
import Quartic77.Early.Batch21Patch2
import Quartic77.Early.Batch21Patch3
import Quartic77.Early.Batch21Patch4
import Quartic77.Early.Batch21Wall0
import Quartic77.Early.Totals

namespace Early77.Cert.P21
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem lowOK (hl : l F0 = val l0) :
    Verify.Sum (curve .low F0 (val a0)) (val lowFinal) (val lowTotal) := by
  have h := (checklow0 hl)
  have hh : Sum (curve .low F0 (val a0)) 1 0 Dyadic.S (26595989196796594295506023932328581812943438980204402346860673975891014922296028330113824434441771300658021849961394814572720369*2^777) lowFinal lowTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem baseOK (hl : l F0 = val l0) :
    Verify.Sum (curve .base F0 (val a0)) (val baseFinal) (val baseTotal) := by
  have h := (join (checkbase0 hl) (checkbase1 hl))
  have hh : Sum (curve .base F0 (val a0)) 14 0 Dyadic.S Dyadic.S baseFinal baseTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem patchOK (hl : l F0 = val l0) :
    Verify.Sum (curve .patch F0 (val a0)) (val patchFinal) (val patchTotal) := by
  have h := (join (join (checkpatch0 hl) (checkpatch1 hl)) (join (checkpatch2 hl) (join (checkpatch3 hl) (checkpatch4 hl))))
  have hh : Sum (curve .patch F0 (val a0)) 49 0 Dyadic.S (14685790416300436525122269273575506922743357718081954468042906875948655298184539923868904929414531941953025625885398785901112853*2^777) patchFinal patchTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem wallOK (hl : l F0 = val l0) :
    Verify.Sum (curve .wall F0 (val a0)) (val wallFinal) (val wallTotal) := by
  have h := (checkwall0 hl)
  have hh : Sum (curve .wall F0 (val a0)) 2 0 Dyadic.S Dyadic.S wallFinal wallTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

end Early77.Cert.P21
