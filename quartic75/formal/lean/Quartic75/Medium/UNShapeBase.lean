import Quartic75.Medium.UNData
import Quartic75.Medium.LNStretch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Geometry of the stretched upper cap

At a nominal ordinate t = Y³ with Y positive, extrapolating the
radial tangent back to X = 0 gives the ordinate Y²(1.89 − 2Y).
It lies on a fixed short vertical segment through the interior
of the oval, so one supporting plane estimate works at every angle.
-/
namespace Mid75.Upper.Shape
noncomputable section
open Real Set
set_option autoImplicit false

variable {b : Bool} {s r X Y t : ℝ}

theorem et_small (b : Bool) : |et b| ≤ tiny := by
  cases b
  · simpa [et] using tiny_pos.le
  · change |eta| ≤ tiny
    rw [abs_of_pos eta_pos]
    refine eta_small.le.trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (show (1/100:ℝ) ≤ 1 by norm_num)) (by decide : 1 ≤ 100)

theorem stretch_diff (b c : Bool) (h : |Y| ≤ 20) :
    |stretch b Y-stretch c Y| ≤ tiny := by
  cases b <;> cases c
  · simpa using tiny_pos.le
  · rw [abs_sub_comm]
    exact stretch_close h
  · exact stretch_close h
  · simpa using tiny_pos.le

theorem Y_bound (hr : r ∈ Icc (1/100:ℝ) 6) : |63/100+r*cos s| ≤ 7 := by
  have h : |r*cos s| ≤ 6 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hr.1] : 0 ≤ r)]
    exact (mul_le_of_le_one_right (by linarith only [hr.1]) (abs_cos_le_one s)).trans hr.2
  linarith only [h, abs_add_le (63/100:ℝ) (r*cos s),
    show |(63/100:ℝ)| ≤ 1 by norm_num]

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

theorem tile_expand {v : ℝ} (h : (point X t).1^2 + (point X t).2^2 ≤ 74/1000)
    (hv : |v-t| ≤ tiny) : tile X v := by
  have h₁ : |(point X t).2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> nlinarith only [h, sq_nonneg (point X t).1]
  have h₂ : |v-t| ≤ 1/1000 := hv.trans (by linarith only [tiny_le 3 (by decide)])
  have hc : (v-t)*(point X t).2 ≤ (1/1000)*(1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hs
  unfold tile
  rw [show (point X v).1 = (point X t).1 from rfl,
      show (point X v).2 = (point X t).2 + (v-t) by unfold point; dsimp; ring]
  linarith only [h, hc, hs]

private theorem tile_height (h : tile X t) : t ≤ 6/10 := by
  have h' : (point X t).2 ≤ 3/10 := by
    unfold tile at h
    nlinarith only [h, sq_nonneg (point X t).1]
  change -(Quartic75.Data.d:ℝ)+t ≤ _ at h'
  linarith only [h', Quartic75.Chart.d_bounds.2]

theorem Y_top (h : tile X (stretch false Y)) : Y ≤ 9/10 := by
  have ht := tile_height h
  by_contra! hy
  rw [stretch_nominal, max_eq_left (by linarith only [hy] : 0 ≤ Y)] at ht
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hy.le 3
  linarith

theorem intercept (hy : 0 ≤ Y) (hz : Y ≤ 9/10) :
    0 ≤ Y^2*(189/100-2*Y) ∧ Y^2*(189/100-2*Y) ≤ 26/100 := by
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
  linarith only [mul_nonneg (sq_nonneg (Y-63/100)) (show 0 ≤ 2*Y+63/100 by linarith)]

theorem near_start (b : Bool) (s : ℝ) :
    let X := (1/100)*sin s
    let Y := 63/100 + (1/100)*cos s
    |X| ≤ 1/100 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1 := by
  let Y := 63/100 + (1/100)*cos s
  have h₁ : 62/100 ≤ Y := by dsimp [Y]; linarith only [neg_one_le_cos s]
  have h₂ : Y ≤ 64/100 := by dsimp [Y]; linarith only [cos_le_one s]
  have hy : 0 ≤ Y := by linarith
  have h : |Y| ≤ 7 := by rw [abs_of_nonneg hy]; linarith
  have he := (abs_le.mp (wall_error b h)).2
  have hs := abs_le.mp (stretch_diff b false (h.trans (by norm_num : (7:ℝ) ≤ 20)))
  rw [stretch_nominal, max_eq_left hy] at he hs
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 62/100) h₁ 3
  have h₄ := pow_le_pow_left₀ hy h₂ 3
  change |(1/100)*sin s| ≤ 1/100 ∧ 23/100 ≤ stretch b Y ∧ stretch b Y ≤ 27/100 ∧
      stretch b Y - (Y^3 + et b*Y) < 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)]
    exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one s)
  · linarith only [hs.1,h₃,tiny_le 3 (by decide)]
  · linarith only [hs.2,h₄,tiny_le 3 (by decide)]
  · linarith only [he,tiny_small]

theorem far_end (h : tile (6*sin s) (stretch false (63/100+6*cos s))) :
    63/100 + 6*cos s ≤ -4 := by
  have hx := (coords h).1
  have hy := Y_top h
  by_contra! h'
  have hc : |6*cos s| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at h₁ h₂
  linarith only [h₁,h₂,sin_sq_add_cos_sq s]

end
end Mid75.Upper.Shape
