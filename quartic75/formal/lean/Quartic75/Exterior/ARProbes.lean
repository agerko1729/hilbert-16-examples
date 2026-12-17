import Quartic75.Exterior.ARData
import Quartic75.Low.LOLog

/-! # Three windows for the two annular period functions -/
namespace RingChord
noncomputable section
open Quartic75 Set
set_option autoImplicit false
set_option maxRecDepth 12000

def start : Fin 3 → ℝ := ![22/10000,5/10^6,1469/10^25]
def stop : Fin 3 → ℝ := ![29/10000,1/10^5,1472/10^25]
def direction : Fin 3 → ℝ := ![-1,1,-1]

theorem endpoints (j : Fin 3) :
    1469/10^25 ≤ start j ∧ start j < stop j ∧ stop j ≤ 29/10000 := by
  fin_cases j <;> norm_num [start,stop]

theorem start_pos (j : Fin 3) : 0 < start j := (lt_of_lt_of_le (by positivity) (endpoints j).1)
theorem stop_pos (j : Fin 3) : 0 < stop j := (start_pos j).trans (endpoints j).2.1

theorem disjoint {j k : Fin 3} (h : j < k) : stop k < start j := by
  fin_cases j <;> fin_cases k <;> first | contradiction | norm_num [start,stop]

theorem direction_abs (j : Fin 3) : |direction j| = 1 := by
  fin_cases j <;> norm_num [direction]

theorem log00 : -6120/1000 ≤ Real.log (22/10000) ∧ Real.log (22/10000) ≤ -6119/1000 := by
  have h : LowChord.LogOK 22 22 (10000) (-6120) (-6119) 1000 := by decide +kernel
  have he := h.bounds (x:=(22/10000:ℝ)) (by norm_num)
  push_cast at he
  exact he

theorem log01 : -5844/1000 ≤ Real.log (29/10000) ∧ Real.log (29/10000) ≤ -5843/1000 := by
  have h : LowChord.LogOK 29 29 (10000) (-5844) (-5843) 1000 := by decide +kernel
  have he := h.bounds (x:=(29/10000:ℝ)) (by norm_num)
  push_cast at he
  exact he

theorem log10 : -12207/1000 ≤ Real.log (5/10^6) ∧ Real.log (5/10^6) ≤ -12206/1000 := by
  have h : LowChord.LogOK 5 5 (10^6) (-12207) (-12206) 1000 := by decide +kernel
  have he := h.bounds (x:=(5/10^6:ℝ)) (by norm_num)
  push_cast at he
  exact he

theorem log11 : -11513/1000 ≤ Real.log (1/10^5) ∧ Real.log (1/10^5) ≤ -11512/1000 := by
  have h : LowChord.LogOK 1 1 (10^5) (-11513) (-11512) 1000 := by decide +kernel
  have he := h.bounds (x:=(1/10^5:ℝ)) (by norm_num)
  push_cast at he
  exact he

theorem log20 : -50273/1000 ≤ Real.log (1469/10^25) ∧ Real.log (1469/10^25) ≤ -50272/1000 := by
  have h : LowChord.LogOK 1469 1469 (10^25) (-50273) (-50272) 1000 := by decide +kernel
  have he := h.bounds (x:=(1469/10^25:ℝ)) (by norm_num)
  push_cast at he
  exact he

theorem log21 : -50271/1000 ≤ Real.log (1472/10^25) ∧ Real.log (1472/10^25) ≤ -50270/1000 := by
  have h : LowChord.LogOK 1472 1472 (10^25) (-50271) (-50270) 1000 := by decide +kernel
  have he := h.bounds (x:=(1472/10^25:ℝ)) (by norm_num)
  push_cast at he
  exact he

theorem extent (j : Fin 3) : -51 ≤ Real.log (start j) ∧ Real.log (stop j) ≤ -58/10 := by
  have hl := Real.log_le_log (by positivity) (endpoints j).1
  have hu := Real.log_le_log (stop_pos j) (endpoints j).2.2
  exact ⟨by linarith only [hl,log20.1],by linarith only [hu,log01.2]⟩

theorem in_band {j : Fin 3} {F : ℝ} (h : Real.exp F ∈ Icc (start j) (stop j)) : F ∈ band := by
  have hl := Real.log_le_log (start_pos j) h.1
  have hu := Real.log_le_log (Real.exp_pos _) h.2
  rw [Real.log_exp] at hl hu
  exact ⟨by linarith only [hl,(extent j).1],by linarith only [hu,(extent j).2]⟩
end
end RingChord
