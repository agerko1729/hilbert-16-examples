import Quartic75.Deep.DPTotal
import Quartic75.Deep.DPEvidence
import Quartic75.Deep.DPBatch10W
import Quartic75.Deep.DPBatch10A0
import Quartic75.Deep.DPBatch10B0
import Quartic75.Deep.DPBatch10B1
import Quartic75.Deep.DPBatch10B2
import Quartic75.Deep.DPBatch10B3
import Quartic75.Deep.DPBatch10B4
import Quartic75.Deep.DPBatch10B5
import Quartic75.Deep.DPBatch10B6
import Quartic75.Deep.DPBatch10B7
import Quartic75.Deep.DPBatch10B8
import Quartic75.Deep.DPBatch10B9
import Quartic75.Deep.DPBatch10B10
import Quartic75.Deep.DPBatch10B11
import Quartic75.Deep.DPBatch10B12
import Quartic75.Deep.DPBatch10B13
import Quartic75.Deep.DPBatch10B14
import Quartic75.Deep.DPBatch10B15
import Quartic75.Deep.DPBatch10B16
import Quartic75.Deep.DPBatch10B17

/-! # Signed bound at probe 10 -/

namespace DeepChord.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

open LateChord.Cert (Sum ArcData WallData join score)

def symTot : ℤ := -1666393008907392725220551342443125406301007418356595171916856800461918635519868236590791111659522515264624361441842683076578521498675702342571859022773227815527520539731401264980010196652624770815813343940422813747178317854475954181904919379400554007988368608833325611389291366789407127398872509154933200795598791917627919421349845066426008216453251072

theorem symSum : Sum r0 186 true 2 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095755456987469286937584681712012509003941400622124615145037057672127908495628014116994287595113436447947855700159273072712186127284838900685019726592152987555815413419024230236347546554612938834051525271711529007297641151612436596818966749387710789140285515152481727659657737701720060173668170553054983223014214213818495573039015398518636244997650788210704384

theorem singleSum : Sum r0 186 false 69 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join (join (join (join checkedB0 checkedB1) (join checkedB2 checkedB3)) (join (join checkedB4 checkedB5) (join checkedB6 (join checkedB7 checkedB8)))) (join (join (join checkedB9 checkedB10) (join checkedB11 checkedB12)) (join (join checkedB13 checkedB14) (join checkedB15 (join checkedB16 checkedB17)))))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (-1) 160 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold LateChord.Cert.Sum at hq
  have hc : 2+69 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=-1) (mag:=160) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end DeepChord.Cert.P10
