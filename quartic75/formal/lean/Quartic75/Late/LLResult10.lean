import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch10W
import Quartic75.Late.LLBatch10A0
import Quartic75.Late.LLBatch10B0
import Quartic75.Late.LLBatch10B1

/-! # Signed bound at probe 10 -/

namespace LateChord.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -6536944067273552050661542453950504079157805885229261500767542673425656378122841591468880124453008821273541719049032310043046183547312260049855225384686821067044576021465603782884760889834660865408640153781693527833172999589781355443910618914354869181200138936100524588388206374053259289829904229865341365362327489919347735855152539007143822634254336

theorem symSum : Sum r0 75 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 26231501763565503383382756759876315104854526956221295138071741772525023329024278372520665263749110199208816192257797022040622745041424343384374157431314437051333939000534045997605394527976787052605121393590442807883062956465864775096148157890075603471364075240702836107147437253112523290632286717242989264831751341614528144273523983866114981871372558172560556032

theorem singleSum : Sum r0 75 false 7 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join checkedB0 checkedB1)
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (1) 57 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+7 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=1) (mag:=57) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P10
