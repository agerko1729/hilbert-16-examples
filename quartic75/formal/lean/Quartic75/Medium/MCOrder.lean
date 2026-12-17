import Quartic75.Medium.MCSample0
import Quartic75.Medium.MCSample1
import Quartic75.Medium.MCSample2
import Quartic75.Medium.MCSample3
import Quartic75.Medium.MCSample4
import Quartic75.Medium.MCSample5
import Quartic75.Medium.MCSample6
import Quartic75.Medium.MCSample7
import Quartic75.Medium.MCBrackets

/-! # Dyadic locations and widths of the four intervals -/
namespace MidChord.Check
open Poly Poly.Model
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 1300
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def lo : Fin 4 → ℝ := ![val b0, val b2, val b4, val b6]
def hi : Fin 4 → ℝ := ![val b1, val b3, val b5, val b7]
def direction : Fin 4 → ℝ := ![-1, 1, -1, 1]

theorem abs_sign (j : Fin 4) : |direction j| = 1 := by
  fin_cases j <;> norm_num [direction]

theorem left0 : val L0 ∈ left := by norm_num [left,val,L0,S]
theorem right0 : val b0 ∈ right := by norm_num [right,val,b0,S]
theorem left1 : val L1 ∈ left := by norm_num [left,val,L1,S]
theorem right1 : val b1 ∈ right := by norm_num [right,val,b1,S]
theorem left2 : val L2 ∈ left := by norm_num [left,val,L2,S]
theorem right2 : val b2 ∈ right := by norm_num [right,val,b2,S]
theorem left3 : val L3 ∈ left := by norm_num [left,val,L3,S]
theorem right3 : val b3 ∈ right := by norm_num [right,val,b3,S]
theorem left4 : val L4 ∈ left := by norm_num [left,val,L4,S]
theorem right4 : val b4 ∈ right := by norm_num [right,val,b4,S]
theorem left5 : val L5 ∈ left := by norm_num [left,val,L5,S]
theorem right5 : val b5 ∈ right := by norm_num [right,val,b5,S]
theorem left6 : val L6 ∈ left := by norm_num [left,val,L6,S]
theorem right6 : val b6 ∈ right := by norm_num [right,val,b6,S]
theorem left7 : val L7 ∈ left := by norm_num [left,val,L7,S]
theorem right7 : val b7 ∈ right := by norm_num [right,val,b7,S]

theorem mem_lo (j : Fin 4) : lo j ∈ right := by
  fin_cases j
  · exact right0
  · exact right2
  · exact right4
  · exact right6

theorem mem_hi (j : Fin 4) : hi j ∈ right := by
  fin_cases j
  · exact right1
  · exact right3
  · exact right5
  · exact right7

theorem ordered (j : Fin 4) : lo j < hi j := by
  fin_cases j <;> norm_num [lo,hi,val,S,b0,b1,b2,b3,b4,b5,b6,b7]

theorem width (j : Fin 4) : hi j - lo j ≤ 1/10^124 := by
  fin_cases j <;> norm_num [lo,hi,val,S,b0,b1,b2,b3,b4,b5,b6,b7]

theorem separated {j k : Fin 4} (h : j < k) : hi j < lo k := by
  fin_cases j <;> fin_cases k <;> norm_num at h <;>
    norm_num [lo,hi,val,S,b0,b1,b2,b3,b4,b5,b6,b7]

end
end MidChord.Check
