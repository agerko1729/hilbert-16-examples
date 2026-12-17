import Quartic75.Low.LOEnd

/-! # Numerical inputs to the four low central brackets -/

namespace LowChord
open Quartic75
noncomputable section
set_option autoImplicit false

structure WallBounds : Prop where
  cut : ∀ {F}, Window F →
    -272454/10-13977347/1000*F-14/10 ≤ diff LowChord.cut F ∧
      diff LowChord.cut F ≤ -272454/10-13977347/1000*F+14/10
  value : ∀ {F}, Window F → 148/10 ≤ shift true F - shift false F ∧
    shift true F - shift false F ≤ 164/10
  slope : ∀ {F}, Window F → 17 ≤ shift true F - shift false F + diff (fun t => (Data.g:ℝ)/Q t) F ∧
    shift true F - shift false F + diff (fun t => (Data.g:ℝ)/Q t) F ≤ 20

def SmallRef : Prop := ∀ {F}, 2/1000 ≤ Real.exp F → |ref F| ≤ 1

structure RefBounds : Prop where
  small : SmallRef
  lower : ∀ {F}, Real.exp F ≤ 1544/10^25 → ref F ≤ -(10^6)
  upper : ∀ {F}, 1546/10^25 ≤ Real.exp F → -500000 ≤ ref F
  slope : ∀ {F}, Real.exp F ≤ 1546/10^25 → ref F ≤ -100000

def start : Fin 4 → ℝ := ![11/100,36/1000,22/10000,1544/10^25]
def stop : Fin 4 → ℝ := ![11413/10^5,44/1000,29/10000,1546/10^25]
def direction : Fin 4 → ℝ := ![1,-1,1,-1]

theorem endpoints (j : Fin 4) :
    154/10^24 ≤ start j ∧ start j < stop j ∧ stop j ≤ 11413/10^5 := by
  fin_cases j <;> norm_num [start,stop]

theorem start_pos (j : Fin 4) : 0 < start j := (lt_of_lt_of_le (by positivity) (endpoints j).1)
theorem stop_pos (j : Fin 4) : 0 < stop j := (start_pos j).trans (endpoints j).2.1

theorem disjoint {j k : Fin 4} (h : j < k) : stop k < start j := by
  fin_cases j <;> fin_cases k <;> first | contradiction | norm_num [start,stop]

theorem direction_abs (j : Fin 4) : |direction j| = 1 := by
  fin_cases j <;> norm_num [direction]

theorem window_of_interval {j : Fin 4} {F : ℝ}
    (hl : start j ≤ Real.exp F) (hr : Real.exp F ≤ stop j) : Window F :=
  ⟨(endpoints j).1.trans hl,hr.trans (endpoints j).2.2⟩

theorem start_window (j : Fin 4) : Window (Real.log (start j)) := by
  apply window_of_interval (j:=j)
  · rw [Real.exp_log (start_pos j)]
  · rw [Real.exp_log (start_pos j)]
    exact (endpoints j).2.1.le

theorem stop_window (j : Fin 4) : Window (Real.log (stop j)) := by
  apply window_of_interval (j:=j)
  · rw [Real.exp_log (stop_pos j)]
    exact (endpoints j).2.1.le
  · rw [Real.exp_log (stop_pos j)]

structure Bracket (j : Fin 4) : Prop where
  left : direction j * test (Real.log (stop j)) < -1
  right : 1 < direction j * test (Real.log (start j))
  slope : ∀ F, start j ≤ Real.exp F → Real.exp F ≤ stop j → 1 < |deriv test F|

end
end LowChord

