import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch50W
import Quartic75.Late.LLBatch50A0
import Quartic75.Late.LLBatch50B0
import Quartic75.Late.LLBatch50B1
import Quartic75.Late.LLBatch50B2
import Quartic75.Late.LLBatch50B3
import Quartic75.Late.LLBatch50B4
import Quartic75.Late.LLBatch50B5
import Quartic75.Late.LLBatch50B6
import Quartic75.Late.LLBatch50B7
import Quartic75.Late.LLBatch50B8
import Quartic75.Late.LLBatch50B9
import Quartic75.Late.LLBatch50B10
import Quartic75.Late.LLBatch50B11

/-! # Signed bound at probe 50 -/

namespace LateChord.Cert.P50
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1666393008907392725220551342442610447326062421962588554647398908100705365349320503132235928990279762760170597444311552223586210689419935875453458720804546514322944529137387093257050781236998500173583667189744941531962280716796606064536943236856465592064007117238539677364093903435154592785601968128963381959539551724009449477325082447014717854278746112

theorem symSum : Sum r0 125 true 2 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095755456987469286937584681709768225927693290492049261593368892700141512015371306339974763277322626774481272504796569312353701214548290059456038163191899840099288693864281741671587919318364571459862958717506005913117518886901343619974658174594153050342002477267283835512049219697123604782949781004320185190607918292513086927613888579138401191440026455599218688

theorem singleSum : Sum r0 125 false 48 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join (join (join checkedB0 (join checkedB1 checkedB2)) (join checkedB3 (join checkedB4 checkedB5))) (join (join checkedB6 (join checkedB7 checkedB8)) (join checkedB9 (join checkedB10 checkedB11))))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (1) 106 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 2+48 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=1) (mag:=106) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P50
