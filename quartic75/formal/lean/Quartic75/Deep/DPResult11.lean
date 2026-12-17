import Quartic75.Deep.DPTotal
import Quartic75.Deep.DPEvidence
import Quartic75.Deep.DPBatch11W
import Quartic75.Deep.DPBatch11A0
import Quartic75.Deep.DPBatch11B0
import Quartic75.Deep.DPBatch11B1
import Quartic75.Deep.DPBatch11B2
import Quartic75.Deep.DPBatch11B3
import Quartic75.Deep.DPBatch11B4
import Quartic75.Deep.DPBatch11B5
import Quartic75.Deep.DPBatch11B6
import Quartic75.Deep.DPBatch11B7
import Quartic75.Deep.DPBatch11B8
import Quartic75.Deep.DPBatch11B9
import Quartic75.Deep.DPBatch11B10
import Quartic75.Deep.DPBatch11B11
import Quartic75.Deep.DPBatch11B12
import Quartic75.Deep.DPBatch11B13
import Quartic75.Deep.DPBatch11B14
import Quartic75.Deep.DPBatch11B15
import Quartic75.Deep.DPBatch11B16
import Quartic75.Deep.DPBatch11B17

/-! # Signed bound at probe 11 -/

namespace DeepChord.Cert.P11
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

open LateChord.Cert (Sum ArcData WallData join score)

def symTot : ℤ := -1666393008907392725220551342443125406301007418356595171916856800461918635519868236590791111659522515264624361441842683076578521498675702342571859022773171616928611335338628839885408411590331784496656879920792252226375143696135130507384638105542896621526372681447916910673000564634011007458318499063526714584090027814362747278343002050141614667414372352

theorem symSum : Sum r0 186 true 2 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095755456987469286937584681712012509003941400622124615145037057672127908495628014116994287595113436447947855700159273072712186127284838900685019726590824508221696080527842645073774454210160516197267596820568763727363818633608841231271254765282574419466480056366265517762666782052387189171335987517319205363540719165506753167906219860288335886062836690507005952

theorem singleSum : Sum r0 186 false 69 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join (join (join (join checkedB0 checkedB1) (join checkedB2 checkedB3)) (join (join checkedB4 checkedB5) (join checkedB6 (join checkedB7 checkedB8)))) (join (join (join checkedB9 checkedB10) (join checkedB11 checkedB12)) (join (join checkedB13 checkedB14) (join checkedB15 (join checkedB16 checkedB17)))))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (1) 160 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold LateChord.Cert.Sum at hq
  have hc : 2+69 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=1) (mag:=160) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end DeepChord.Cert.P11
