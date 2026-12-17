import Quartic77.Flow.CCShapeBase
import Quartic77.Upper.Chord.BPolarBase

/-! # Extension of Flow.CCShapeBase down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider.Shape
noncomputable section
open Center77.Shape
open Real Set
set_option autoImplicit false

variable {j b : Bool} {s r X Y t : ℝ}

theorem X_bound (hr : r ∈ Icc (1/10^4042:ℝ) 6) : |r*sin s| ≤ 7 := by
  have h : 0 ≤ r := by linarith only [hr.1]
  rw [abs_mul, abs_of_nonneg h]
  exact (mul_le_of_le_one_right h (abs_sin_le_one s)).trans (hr.2.trans (by norm_num))

theorem Y_bound (hr : r ∈ Icc (1/10^4042:ℝ) 6) : |offset j+r*cos s| ≤ 7 := by
  have h : |r*cos s| ≤ 6 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hr.1] : 0 ≤ r)]
    exact (mul_le_of_le_one_right (by linarith only [hr.1]) (abs_cos_le_one s)).trans hr.2
  linarith only [h, abs_add_le (offset j:ℝ) (r*cos s),
    (offset_size j).2]

theorem start_above_le (b : Bool) (s : ℝ) (hr : |r| ≤ 1/10^4042) :
    let X := r*sin s
    let Y := 63/100 + r*cos s
    |X| ≤ 1/10^4042 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^4038 := by
  have hsin : |r*sin s| ≤ 1/10^4042 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one s)).trans hr
  have hcos : |r*cos s| ≤ 1/10^4042 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)).trans hr
  let Y := 63/100 + r*cos s
  have h₁ : 62/100 ≤ Y := by dsimp [Y]; linarith only [(abs_le.mp hcos).1]
  have h₂ : Y ≤ 64/100 := by dsimp [Y]; linarith only [(abs_le.mp hcos).2]
  have hy : 0 ≤ Y := by linarith
  have h : |Y| ≤ 7 := by rw [abs_of_nonneg hy]; linarith
  have he := (abs_le.mp (wall_error b h)).2
  have hs := abs_le.mp (stretch_diff b false (h.trans (by norm_num : (7:ℝ) ≤ 20)))
  rw [stretch_nominal, max_eq_left hy] at he hs
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 62/100) h₁ 3
  have h₄ := pow_le_pow_left₀ hy h₂ 3
  change |r*sin s| ≤ 1/10^4042 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^4038
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsin
  · linarith only [hs.1,h₃,tiny_le 3 (by decide)]
  · linarith only [hs.2,h₄,tiny_le 3 (by decide)]
  · linarith only [he,tiny_le 12126 (by decide)]

theorem start_above (b : Bool) (s : ℝ) :
    let X := (1/10^4042)*sin s
    let Y := 63/100 + (1/10^4042)*cos s
    |X| ≤ 1/10^4042 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^4038 :=
  start_above_le b s (r:=1/10^4042) (by rw [abs_of_nonneg (by positivity)])

theorem start_below_le (b : Bool) (s : ℝ) (hr : |r| ≤ 1/10^4042) :
    let X := r*sin s
    let Y := 0 + r*cos s
    |X| ≤ 1/10^4042 ∧ 0 ≤ stretch b Y ∧ stretch b Y ≤ 2/10^12126 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^4038 := by
  have hsin : |r*sin s| ≤ 1/10^4042 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one s)).trans hr
  have hcos : |r*cos s| ≤ 1/10^4042 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)).trans hr
  let Y := 0+r*cos s
  have hy : |Y| ≤ 1/10^4042 := by
    dsimp [Y]; rw [zero_add];exact hcos
  have h := (abs_le.mp (wall_error b (hy.trans (by norm_num : (1/10^4042:ℝ) ≤ 7)))).2
  have hs := le_of_abs_le (stretch_diff b false (hy.trans (by norm_num : (1/10^4042:ℝ) ≤ 20)))
  have hm : stretch false Y ≤ 1/10^12126 := by
    rw [stretch_nominal]
    linarith only [pow_le_pow_left₀ (le_max_right Y 0) (max_le (le_of_abs_le hy) (by norm_num)) 3]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hy 3
  rw [← abs_pow] at h₃
  change |r*sin s| ≤ 1/10^4042 ∧ 0 ≤ stretch b Y ∧ stretch b Y ≤ 2/10^12126 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^4038
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsin
  · cases b
    · rw [stretch_nominal]; positivity
    · exact (stretch_pos _).le
  · linarith only [hs,hm,tiny_le 12126 (by decide)]
  · linarith only [h,hm,(abs_le.mp h₃).1,tiny_le 12126 (by decide)]

theorem start_below (b : Bool) (s : ℝ) :
    let X := (1/10^4042)*sin s
    let Y := 0 + (1/10^4042)*cos s
    |X| ≤ 1/10^4042 ∧ 0 ≤ stretch b Y ∧ stretch b Y ≤ 2/10^12126 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^4038 :=
  start_below_le b s (r:=1/10^4042) (by rw [abs_of_nonneg (by positivity)])

end
end Center77.Wider.Shape
