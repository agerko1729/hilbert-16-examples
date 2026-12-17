import Quartic77.Early.Batch00Ratio0
import Quartic77.Early.Batch00Low0
import Quartic77.Early.Batch00Base0
import Quartic77.Early.Batch00Base1
import Quartic77.Early.Batch00Patch0
import Quartic77.Early.Batch00Patch1
import Quartic77.Early.Batch00Patch2
import Quartic77.Early.Batch00Patch3
import Quartic77.Early.Batch00Patch4
import Quartic77.Early.Batch00Patch5
import Quartic77.Early.Batch00Patch6
import Quartic77.Early.Batch00Wall0
import Quartic77.Early.Batch00Wall1
import Quartic77.Early.Batch00Jump0
import Quartic77.Early.Batch00Jump1
import Quartic77.Early.Batch00Top0
import Quartic77.Early.Totals

namespace Early77.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem ratioOK (hl : l F0 = val l0) :
    Verify.Sum (curve .ratio F0 (val a0)) (val ratioFinal) (val ratioTotal) := by
  have h := (checkratio0 hl)
  have hh : Sum (curve .ratio F0 (val a0)) 1 0 Dyadic.S (21661481985318866090456360813617841433097164651373566993519371723551728967231450179999800047688590453885868835635965307026972721*2^777) ratioFinal ratioTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem lowOK (hl : l F0 = val l0) :
    Verify.Sum (curve .low F0 (val a0)) (val lowFinal) (val lowTotal) := by
  have h := (checklow0 hl)
  have hh : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S (48616424353510624433023309177796621172132842183709477918489035335372799679191641903748175143886815606125849126591240195736838871*2^779) lowFinal lowTotal :=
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
  have hh : Sum (curve .patch F0 (val a0)) 76 0 Dyadic.S (17854232865714911903911921688303688293830250991553781526161901983938284684782394425021192272420401460584172482705779500187098251*2^779) patchFinal patchTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem wallOK (hl : l F0 = val l0) :
    Verify.Sum (curve .wall F0 (val a0)) (val wallFinal) (val wallTotal) := by
  have h := (join (checkwall0 hl) (checkwall1 hl))
  have hh : Sum (curve .wall F0 (val a0)) 16 0 Dyadic.S Dyadic.S wallFinal wallTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem jumpOK (hl : l F0 = val l0) :
    Verify.Sum (curve .jump F0 (val a0)) (val jumpFinal) (val jumpTotal) := by
  have h := (join (checkjump0 hl) (checkjump1 hl))
  have hh : Sum (curve .jump F0 (val a0)) 13 0 Dyadic.S Dyadic.S jumpFinal jumpTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

theorem topOK (hl : l F0 = val l0) :
    Verify.Sum (curve .top F0 (val a0)) (val topFinal) (val topTotal) := by
  have h := (checktop0 hl)
  have hh : Sum (curve .top F0 (val a0)) 1 0 Dyadic.S Dyadic.S topFinal topTotal :=
    h.replace (by decide +kernel)
  exact hh.all hl (by decide) (by decide +kernel)

end Early77.Cert.P00
