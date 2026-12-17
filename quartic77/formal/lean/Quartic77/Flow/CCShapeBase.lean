import Quartic77.Flow.CCTile
import Quartic77.Flow.CCPolarBase

/-! # Elementary bounds for the two angular charts -/
namespace Center77.Shape
noncomputable section
open Real Set
set_option autoImplicit false

variable {j b : Bool} {s r X Y t : ℝ}

theorem offset_size (j : Bool) : 0 ≤ offset j ∧ |offset j| ≤ 1 := by
  cases j <;> norm_num [offset]

theorem X_bound (hr : r ∈ Icc (1/10^42:ℝ) 6) : |r*sin s| ≤ 7 := by
  have h : 0 ≤ r := by linarith only [hr.1]
  rw [abs_mul, abs_of_nonneg h]
  exact (mul_le_of_le_one_right h (abs_sin_le_one s)).trans (hr.2.trans (by norm_num))

theorem et_small (b : Bool) : |et b| ≤ tiny := by
  cases b
  · simpa [et, Cap77.ep] using tiny_pos.le
  · change |eta| ≤ tiny
    rw [abs_of_pos eta_pos]
    refine eta_small.le.trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (show (1/100:ℝ) ≤ 1 by norm_num)) (by decide : 1 ≤ 10)

theorem stretch_diff (b c : Bool) (h : |Y| ≤ 20) :
    |stretch b Y-stretch c Y| ≤ tiny := by
  cases b <;> cases c
  · simpa using tiny_pos.le
  · rw [abs_sub_comm]
    exact stretch_close h
  · exact stretch_close h
  · simpa using tiny_pos.le

theorem Y_bound (hr : r ∈ Icc (1/10^42:ℝ) 6) : |offset j+r*cos s| ≤ 7 := by
  have h : |r*cos s| ≤ 6 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hr.1] : 0 ≤ r)]
    exact (mul_le_of_le_one_right (by linarith only [hr.1]) (abs_cos_le_one s)).trans hr.2
  linarith only [h, abs_add_le (offset j:ℝ) (r*cos s),
    (offset_size j).2]

theorem wall_error (b : Bool) (h : |Y| ≤ 7) :
    |stretch b Y - stretch false Y - et b*Y| ≤ 8*tiny := by
  have ht := stretch_diff b false (h.trans (by norm_num : (7:ℝ) ≤ 20))
  have he : |et b*Y| ≤ tiny*7 := by
    rw [abs_mul]
    exact mul_le_mul (et_small b) h (abs_nonneg _) tiny_pos.le
  linarith only [ht, he, abs_sub (stretch b Y - stretch false Y) (et b*Y)]

theorem correction (b : Bool) (h : |Y| ≤ 7) :
    -8*tiny ≤ stretch b Y - (Y^3 + et b*Y) := by
  have he := (abs_le.mp (wall_error b h)).1
  have hm : Y^3 ≤ stretch false Y := by
    rw [stretch_nominal]
    rcases le_total 0 Y with hy | hy
    · rw [max_eq_left hy]
    · rw [max_eq_right hy]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Y) hy]
  linarith only [he, hm]

theorem t_bound (b : Bool) (hy : |Y| ≤ 7) : |stretch b Y| ≤ 500 := by
  have h := abs_le.mp (stretch_diff b false (hy.trans (by norm_num : (7:ℝ) ≤ 20)))
  have h₁ := le_max_right Y 0
  have h₂ : max Y 0 ≤ 7 := max_le (le_of_abs_le hy) (by norm_num)
  rw [stretch_nominal] at h
  rw [abs_le]
  exact ⟨by linarith only [h.1,pow_nonneg h₁ 3,tiny_small],
         by linarith only [h.2,pow_le_pow_left₀ h₁ h₂ 3,tiny_small]⟩

private theorem tile_height (h : tile j X t) : t ≤ 76/100 := by
  have hh := abs_le.mp (y_abs h)
  cases j <;> simp only [point,sgn,Bool.false_eq_true,if_false,if_true] at hh <;>
    linarith only [hh.1,hh.2,Quartic77.Fixed.Chart.d_bounds.1,Quartic77.Fixed.Chart.d_bounds.2]

theorem Y_top (h : tile j X (stretch false Y)) : Y ≤ 92/100 := by
  have ht := tile_height h
  by_contra! hy
  rw [stretch_nominal, max_eq_left (by linarith only [hy] : 0 ≤ Y)] at ht
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 92/100) hy.le 3
  linarith

/-- The radial tangent always meets X = 0 at a point with nonpositive deficit. -/
theorem intercept (hy : 0 ≤ Y) (h : tile j X (stretch false Y)) :
    0 ≤ sgn j*(Y^2*(3*offset j - 2*Y)) ∧ sgn j*(Y^2*(3*offset j - 2*Y)) ≤ 43/100 := by
  have hz := Y_top h
  have hh := abs_le.mp (y_abs h)
  rw [stretch_nominal, max_eq_left hy] at hh
  cases j
  · simp only [offset,sgn,point,Bool.false_eq_true,if_false] at hh ⊢
    constructor
    · linarith only [pow_nonneg hy 3]
    · linarith only [hh.1,Quartic77.Fixed.Chart.d_bounds.1]
  · simp only [offset,sgn,if_true,one_mul]
    refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
    linarith only [mul_nonneg (sq_nonneg (Y-63/100)) (show 0 ≤ 2*Y+63/100 by linarith)]

theorem start_above (b : Bool) (s : ℝ) :
    let X := (1/10^42)*sin s
    let Y := 63/100 + (1/10^42)*cos s
    |X| ≤ 1/10^42 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^38 := by
  let Y := 63/100 + (1/10^42)*cos s
  have h₁ : 62/100 ≤ Y := by dsimp [Y]; linarith only [neg_one_le_cos s]
  have h₂ : Y ≤ 64/100 := by dsimp [Y]; linarith only [cos_le_one s]
  have hy : 0 ≤ Y := by linarith
  have h : |Y| ≤ 7 := by rw [abs_of_nonneg hy]; linarith
  have he := (abs_le.mp (wall_error b h)).2
  have hs := abs_le.mp (stretch_diff b false (h.trans (by norm_num : (7:ℝ) ≤ 20)))
  rw [stretch_nominal, max_eq_left hy] at he hs
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 62/100) h₁ 3
  have h₄ := pow_le_pow_left₀ hy h₂ 3
  change |(1/10^42)*sin s| ≤ 1/10^42 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^38
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^42)]
    exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one s)
  · linarith only [hs.1,h₃,tiny_le 3 (by decide)]
  · linarith only [hs.2,h₄,tiny_le 3 (by decide)]
  · linarith only [he,tiny_le 126 (by decide)]

theorem start_below (b : Bool) (s : ℝ) :
    let X := (1/10^42)*sin s
    let Y := 0 + (1/10^42)*cos s
    |X| ≤ 1/10^42 ∧ 0 ≤ stretch b Y ∧ stretch b Y ≤ 2/10^126 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^38 := by
  let Y := 0+(1/10^42)*cos s
  have hy : |Y| ≤ 1/10^42 := by
    dsimp [Y]; rw [zero_add,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^42)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one s)
  have h := (abs_le.mp (wall_error b (hy.trans (by norm_num : (1/10^42:ℝ) ≤ 7)))).2
  have hs := le_of_abs_le (stretch_diff b false (hy.trans (by norm_num : (1/10^42:ℝ) ≤ 20)))
  have hm : stretch false Y ≤ 1/10^126 := by
    rw [stretch_nominal]
    linarith only [pow_le_pow_left₀ (le_max_right Y 0) (max_le (le_of_abs_le hy) (by norm_num)) 3]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hy 3
  rw [← abs_pow] at h₃
  change |(1/10^42)*sin s| ≤ 1/10^42 ∧ 0 ≤ stretch b Y ∧ stretch b Y ≤ 2/10^126 ∧
      stretch b Y - (Y^3 + et b*Y) < 1/10^38
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^42)]
    exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one s)
  · cases b
    · rw [stretch_nominal]; positivity
    · exact (stretch_pos _).le
  · linarith only [hs,hm,tiny_le 126 (by decide)]
  · linarith only [h,hm,(abs_le.mp h₃).1,tiny_le 126 (by decide)]

theorem far_end (h : tile j (6*sin s) (stretch false (offset j+6*cos s))) :
    offset j+6*cos s ≤ -4 := by
  have hx := (coords h).1
  have hy := Y_top h
  have ho := offset_size j
  by_contra! h'
  have hc : |6*cos s| ≤ 5 := abs_le.mpr ⟨by linarith [le_of_abs_le ho.2],by linarith [ho.1]⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at h₁ h₂
  linarith only [h₁,h₂,sin_sq_add_cos_sq s]

end
end Center77.Shape
