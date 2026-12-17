import Quartic75.Late.LLTotal
import Quartic75.Late.LLEvidence
import Quartic75.Late.LLBatch20W
import Quartic75.Late.LLBatch20A0
import Quartic75.Late.LLBatch20B0
import Quartic75.Late.LLBatch20B1
import Quartic75.Late.LLBatch20B2

/-! # Signed bound at probe 20 -/

namespace LateChord.Cert.P20
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

def symTot : ℤ := -1633034033510818637078723120652182009889782709330836465789642295743009480681351232518214805867094927755678524957286095113368193577147806335372923980468343794623334270546742869978896829943972006393515005461827398028960791239449506375408558116950768006241461602590788166952643491318652551697146689794038909384313817279588303734300011438092952555944411136

theorem symSum : Sum r0 75 true 1 0 sa0 S ja0 symTot := by
  have h := checkedA0
  exact h.replace (by decide +kernel)

def singleTot : ℤ := 25155839222989837393013146770404436420677093212809605540727845395391693899627567201693007205400584428749392306198462383283443874099181636227974536746589227545243638783092362469776546873061768248545686941048571460275217782113573014945877158517843050934657384306673363968421208758685296253526556166587955709784513031835382988947638709240158441686353314965465595904

theorem singleSum : Sum r0 75 false 10 sa0 sb0 ja0 jb0 singleTot := by
  have h := (join checkedB0 (join checkedB1 checkedB2))
  exact h.replace (by decide +kernel)

theorem net : 0 < score r0 wd ja0 jb0 symTot singleTot (-1) 57 := by
  decide +kernel

theorem evidence : Evidence := by
  have hp := symSum.initial
  have hq := singleSum
  unfold Sum at hq
  have hc : 1+10 ≤ 1000 := by decide
  obtain ⟨ha, hb⟩ := panel_markers hp hq hc (by positivity) hv
  have h := anchor ha hb
  exact ⟨h, signed (wd:=wd) (i:=-1) (mag:=57) ht h wall hp hq hc
    (by norm_num) (by decide) net⟩

end LateChord.Cert.P20
