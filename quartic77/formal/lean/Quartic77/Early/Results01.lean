import Quartic77.Early.Batch01Ratio0
import Quartic77.Early.Batch01Low0
import Quartic77.Early.Batch01Base0
import Quartic77.Early.Batch01Base1
import Quartic77.Early.Batch01Patch0
import Quartic77.Early.Batch01Patch1
import Quartic77.Early.Batch01Patch2
import Quartic77.Early.Batch01Patch3
import Quartic77.Early.Batch01Patch4
import Quartic77.Early.Batch01Patch5
import Quartic77.Early.Batch01Patch6
import Quartic77.Early.Batch01Wall0
import Quartic77.Early.Batch01Wall1
import Quartic77.Early.Totals

namespace Early77.Cert.P01
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem ratioOK (hl : l F0 = val l0) :
    Verify.Sum (curve .ratio F0 (val a0)) (val ratioFinal) (val ratioTotal) := by
  have h := (checkratio0 hl)
  have hh : Sum (curve .ratio F0 (val a0)) 1 0 Dyadic.S (5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991326756743179*2^779) ratioFinal ratioTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem lowOK (hl : l F0 = val l0) :
    Verify.Sum (curve .low F0 (val a0)) (val lowFinal) (val lowTotal) := by
  have h := (checklow0 hl)
  have hh : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S (97232848707021248866046618355593242344223288052476685652507997893654641140930936808788442574186458039735518677172875071773301879*2^778) lowFinal lowTotal :=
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
  have h := (join (join (checkpatch0 hl) (join (checkpatch1 hl) (checkpatch2 hl))) (join (join (checkpatch3 hl) (checkpatch4 hl)) (join (checkpatch5 hl) (checkpatch6 hl))))
  have hh : Sum (curve .patch F0 (val a0)) 76 0 Dyadic.S (35708465731429823807823843376607376587647854682119732054492269151415260611348341041454211754103908365877290032310000571349212627*2^778) patchFinal patchTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem wallOK (hl : l F0 = val l0) :
    Verify.Sum (curve .wall F0 (val a0)) (val wallFinal) (val wallTotal) := by
  have h := (join (checkwall0 hl) (checkwall1 hl))
  have hh : Sum (curve .wall F0 (val a0)) 16 0 Dyadic.S Dyadic.S wallFinal wallTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

end Early77.Cert.P01
