import Quartic75.Low.LOData

/-! # Densities on the two axes of the reference ellipse -/

namespace LowChord.Mid
open Quartic75
noncomputable section
set_option autoImplicit false

def density (i : Bool) (z : ℝ) := H i z / (C i * z^2)
def W₀ (s : ℝ) := density false (B false s)

private lemma cast_range {x y z : ℚ} (h : x ≤ y ∧ y ≤ z) :
    (x:ℝ) ≤ y ∧ (y:ℝ) ≤ z := ⟨Rat.cast_le.mpr h.1,Rat.cast_le.mpr h.2⟩

theorem p_range : (102575/10^5:ℝ) ≤ Data.p ∧ (Data.p:ℝ) ≤ 102576/10^5 := by
  have h := cast_range Data.p_bounds
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem q_range : (125318/10^4:ℝ) ≤ Data.q ∧ (Data.q:ℝ) ≤ 125319/10^4 := by
  have h := cast_range Data.q_bounds
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

theorem C_one (i : Bool) : 1 ≤ C i := by
  cases i
  · exact le_trans (by norm_num) p_range.1
  · exact le_trans (by norm_num) q_range.1

theorem a_range : (7778/10^6:ℝ) ≤ a true ∧ a true ≤ 7779/10^6 := by
  have h := cast_range Data.a3_bounds
  push_cast at h
  change _ ≤ (Data.a3:ℝ) ∧ (Data.a3:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

theorem b_range : (16872/10^6:ℝ) ≤ -b true ∧ -b true ≤ 16873/10^6 := by
  have h := cast_range Data.a4_bounds
  push_cast at h
  change _ ≤ -(Data.a4:ℝ) ∧ -(Data.a4:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

theorem c_range : (9143/10^6:ℝ) ≤ c true ∧ c true ≤ 9144/10^6 := by
  have h := cast_range Data.a5_bounds
  push_cast at h
  change _ ≤ (Data.a5:ℝ) ∧ (Data.a5:ℝ) ≤ _
  constructor <;> linarith only [h.1,h.2]

end
end LowChord.Mid
