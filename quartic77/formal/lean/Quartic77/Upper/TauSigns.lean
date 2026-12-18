import Quartic77.Upper.TauWord

/-! Kernel checks of the strict sign of the contact curl. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

open Chord (M)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
theorem curl_hi : curl.hi ≤ -(10:ℤ)^64 := by decide +kernel
theorem den_range : 0 < den.lo ∧ den.hi ≤ M := by decide +kernel
theorem down : (first.part true).hi < 0 := by decide +kernel

variable {x y : ℝ}
theorem Near.den_bounds (h : Near x y) (k : Bool) : 0 < den.val k x y ∧ den.val k x y ≤ 1 := by
  obtain ⟨hl,hr⟩ := den.bounds k h
  have hp : (0:ℝ) < den.lo := by exact_mod_cast den_range.1
  have ho : (den.hi:ℝ) ≤ M := by exact_mod_cast den_range.2
  exact ⟨pos_of_mul_pos_right (hp.trans_le hl) Chord.Mreal.le,
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr.trans ho) Chord.Mreal⟩
theorem Near.anti (h : Near x y) (k : Bool) : (first.part true).val k x y < 0 :=
  neg_of_mul_neg_right (((first.part true).bounds k h).2.trans_lt
    (show ((first.part true).hi : ℝ) < 0 by exact_mod_cast down)) Chord.Mreal.le
theorem Near.negative (h : Near x y) (k : Bool) : curl.val k x y ≤ -Clear.dec 316 := by
  have hi : (curl.hi:ℝ) ≤ -(10:ℝ)^64 := by exact_mod_cast curl_hi
  have hh := (curl.bounds k h).2.trans hi
  apply le_of_mul_le_mul_left _ Chord.Mreal
  refine hh.trans_eq ?_
  rw [Chord.Mval,Clear.dec,one_div_pow,mul_neg,mul_one_div,
    show (10:ℝ)^380 = 10^64*10^316 from pow_add _ 64 316,mul_div_cancel_right₀ _ (by positivity)]

end Tau

end
end Quartic77.Upper
