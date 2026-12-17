import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch31W
import Quartic75.Late.LLBatch31A0
import Quartic75.Late.LLBatch31B0
import Quartic75.Late.LLBatch31B1
import Quartic75.Late.LLBatch31B2

/-! # Signed bound at probe 31 -/

namespace LateChord.Cert.P31
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1666359165532926035496279754720432370333095851744130503431952064370336197663058255856008630098099135715989921933995219399321755816410632214895843187493452130052791773337126623026355567035835226615438230625171285123673190919404767109774755849424283632870112847231716328398973888280887800490600642173192616070268557788032679400513371443999885642933731328

theorem symSum : Sum r0 75 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095796294599737346723230905212289058849196574666499722874027827438260930918705277688254848515693363825537231856105472839388869838169692609743814317666730641891650934742263632447259759314965642546945466255497276377801707123763465332051796593448797195124628178673866207428842649314265623636524098334748936143018749595704750777094673152439491464702292331287543808

theorem singleSum : Sum r0 75 false 12 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join checkedB0 (join checkedB1 checkedB2))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (-1) 57 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+12 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=-1) (mag:=57) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P31
