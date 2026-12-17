import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch41W
import Quartic75.Late.LLBatch41A0
import Quartic75.Late.LLBatch41B0
import Quartic75.Late.LLBatch41B1
import Quartic75.Late.LLBatch41B2
import Quartic75.Late.LLBatch41B3
import Quartic75.Late.LLBatch41B4

/-! # Signed bound at probe 41 -/

namespace LateChord.Cert.P41
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1666393008901422841579445266029686345350420888566316130861692132562603379303223548215435084679126102029249726757282403418854468517789898054817856465096388847023903515275293830713085701527319659918822359953417207708624847424973882237941886280878353737174598692035920602117144735493450961813316393982798810252441308832794639634580295993216645774358609920

theorem symSum : Sum r0 89 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095755456986148462616209918856918774123699038918794655623487119279096852445698019421260265784966271069007417553040453536507155829201157709751642067622520167486675458475860374857932157839863462104991914152157068691099902710549674067952840321573936679114879212534705202300907307441875320641984485237828694033164133271762324616430081396752643679833208635015561216

theorem singleSum : Sum r0 89 false 18 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join (join checkedB0 checkedB1) (join checkedB2 (join checkedB3 checkedB4)))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (1) 70 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+18 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=1) (mag:=70) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P41
