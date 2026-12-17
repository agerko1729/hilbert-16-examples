import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch11W
import Quartic75.Late.LLBatch11A0
import Quartic75.Late.LLBatch11B0
import Quartic75.Late.LLBatch11B1

/-! # Signed bound at probe 11 -/

namespace LateChord.Cert.P11
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -6536944067273552050661542453950504079140045831546743436448669678541282805112933921771647644742341375099107300005592528825866376669335488919329340868646482086037842987520817260889146189861214087622083098421385827192500126115627956409591506068675155671749043431574136205574370113158356263756483155131074411921820375185858738826100515078893500515745792

theorem symSum : Sum r0 75 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 26231501763565503383382756759876315104854157867970289090627579995816760490309807470610382791122481106065686388354941923789721806182714616272253327010568467753656524655852157107537013963317706154578528060828891855162133911715284670284496323152916439590643668323303966063825058218020262117169741825376275166519047298226174065169419256876824145354302978715486781440

theorem singleSum : Sum r0 75 false 7 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join checkedB0 checkedB1)
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (-1) 57 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+7 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=-1) (mag:=57) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P11
