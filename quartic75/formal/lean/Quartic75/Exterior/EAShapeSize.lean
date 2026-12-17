import Quartic75.Exterior.EAFanNominal
import Quartic75.Exterior.EAFanTwin

/-! # Perturbation bounds for the annular coordinates -/

namespace Annular75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {w u y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma y_size (s : ℝ) (hr : r ∈ rr) : |Y s r| ≤ 7 := by
  have hp : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/10^6).trans hr.1
  rw [Y,abs_mul,abs_of_nonneg hp]
  exact (mul_le_of_le_one_right hp (Real.abs_sin_le_one s)).trans (by linarith only [hr.2])

lemma Xpair (j : Bool) (s : ℝ) (hr : r ∈ rr) : PairBound tiny G (X j true s r) (X j false s r) :=
  Fan.pair (y_size s hr)

lemma Xrpair (j : Bool) (s : ℝ) (hr : r ∈ rr) :
    PairBound tiny (2*G) (Xr j true s r) (Xr j false s r) := by
  have h := (Fan.pairY (y_size s hr)).mul (Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s))
  rw [mul_one] at h
  exact h

lemma depth_error (b : Bool) (hy : |y| ≤ 7) : |depth b y-depth false y| ≤ 1/10^12 := by
  cases b
  · rw [sub_self,abs_zero]; norm_num
  · have h := suppressed (m:=1) (n:=1) (by decide)
    rw [pow_one] at h
    exact (Fan.pairDepth hy).close.trans
      (h.trans (one_div_le_one_div_of_le (by positivity) (G_ge 12 (by decide))))

end Shape

end
end Annular75
