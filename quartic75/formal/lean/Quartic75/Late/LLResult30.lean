import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch30W
import Quartic75.Late.LLBatch30A0
import Quartic75.Late.LLBatch30B0
import Quartic75.Late.LLBatch30B1
import Quartic75.Late.LLBatch30B2

/-! # Signed bound at probe 30 -/

namespace LateChord.Cert.P30
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1666359165532926035496279754720432370333095858512750904866034258913629266066789249533237830186058306515144538267449357347591003022945261919402530682299866816787425833485485272459451654323849096307441213602146973303296363735828448058974108747921090344717237298538486356332422714192618755061771158196927331469461533747829747401685077207558955280491347968

theorem symSum : Sum r0 75 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25095796294599737346723230905212289058849196565883714194285472309509494234113562427350419354968037787441285816637771693112078006613979645084116744284407627729431784437359014938241153687384267662901903658512263355778842275663753628770368484490451714986235797357965602923798967270174782647784121612080596954569497154650245665345730453909309063784691555358390353920

theorem singleSum : Sum r0 75 false 12 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join checkedB0 (join checkedB1 checkedB2))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (1) 57 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+12 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=1) (mag:=57) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P30
