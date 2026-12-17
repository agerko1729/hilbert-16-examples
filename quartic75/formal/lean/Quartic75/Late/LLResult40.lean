import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch40W
import Quartic75.Late.LLBatch40A0
import Quartic75.Late.LLBatch40B0
import Quartic75.Late.LLBatch40B1
import Quartic75.Late.LLBatch40B2
import Quartic75.Late.LLBatch40B3
import Quartic75.Late.LLBatch40B4

/-! # Signed bound at probe 40 -/

namespace LateChord.Cert.P40
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1666393008901422841579445266029686345350420888566316130861811530235425331275200515015351230766973089927850829031504585646677269677743728344763199530890541449712957323816793797633050046406266786110056772667888484201232822242979936738934224040723677147275954134383604751827351886151537673841829409958703435818900754808073194547579795724961313989324701696

theorem symSum : Sum r0 89 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095755456986148462616209918856918774123699038918794655623502481311091441710620597533632234178823088323738269254598780991243884707484218374417144219786065984185731457544097532847940057233984041775814963036706989828866626333184954093396536091672037969515595981190518484665093282803584858145506302894066529187736892322581122759966665056003585580131854564563353600

theorem singleSum : Sum r0 89 false 18 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join (join checkedB0 checkedB1) (join checkedB2 (join checkedB3 checkedB4)))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (-1) 70 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+18 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=-1) (mag:=70) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P40
