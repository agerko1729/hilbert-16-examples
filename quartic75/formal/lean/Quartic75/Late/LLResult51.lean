import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch51W
import Quartic75.Late.LLBatch51A0
import Quartic75.Late.LLBatch51B0
import Quartic75.Late.LLBatch51B1
import Quartic75.Late.LLBatch51B2
import Quartic75.Late.LLBatch51B3
import Quartic75.Late.LLBatch51B4
import Quartic75.Late.LLBatch51B5
import Quartic75.Late.LLBatch51B6
import Quartic75.Late.LLBatch51B7
import Quartic75.Late.LLBatch51B8
import Quartic75.Late.LLBatch51B9
import Quartic75.Late.LLBatch51B10
import Quartic75.Late.LLBatch51B11

/-! # Signed bound at probe 51 -/

namespace LateChord.Cert.P51
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1666393008907392725220551342442610447326062421962588554647398908100705365349320503132235928990269463580671697516431419878197054103009639456145234921384847199621676906960580035618241040265421931569335706243211179391048401551222149288454460409889873569979747864829820284889258288425737770241811021001965187718812266643243217513829217474799501998171357184

theorem symSum : Sum r0 125 true 2 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095755456987469286937584681709768225927693290492049261593368892700141512015371306339974763277278727519705267886054221176346730845948343012667962541564704123290843123718091653986614920232708523727267339725131429349176789937770765840372804648797109947150093843461308789979708769982357500079474950145572185161832496878876564464904635116220628905574823935485149184

theorem singleSum : Sum r0 125 false 48 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join (join (join checkedB0 (join checkedB1 checkedB2)) (join checkedB3 (join checkedB4 checkedB5))) (join (join checkedB6 (join checkedB7 checkedB8)) (join checkedB9 (join checkedB10 checkedB11))))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (-1) 106 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 2+48 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=-1) (mag:=106) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P51
