import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch21W
import Quartic75.Late.LLBatch21A0
import Quartic75.Late.LLBatch21B0
import Quartic75.Late.LLBatch21B1
import Quartic75.Late.LLBatch21B2

/-! # Signed bound at probe 21 -/

namespace LateChord.Cert.P21
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1633034033510818637078723120652182009889776090783708474280752055505622199288806290349310124368103905781355462240428857066560893907411031953527505215470834933315707320715224234732623817337313733190059875225213948998330222588578115587348804068927014570009481847098168732436048114629792151924757322607412069362915267970643151441692668629085488782241693696

theorem symSum : Sum r0 75 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25155839222989837393013146770404436420677105543515474620131670627854957423235418750802593120493331800886670125884525091189501145045139825340999103632587604083466709559065957535764509056013327858492173243764330305404188356677406562594928199345617390474701479800403962019768285752463009455226169665312621616622890835346582708841058550374523478631036325855726927872

theorem singleSum : Sum r0 75 false 10 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join checkedB0 (join checkedB1 checkedB2))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (1) 57 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+10 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=1) (mag:=57) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P21
