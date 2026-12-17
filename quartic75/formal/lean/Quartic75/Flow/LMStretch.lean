import Quartic75.Flow.LMStretchBase
import Quartic75.Flow.LMStretchBounds

/-! # Uniform value and derivative estimates on the wall chart -/
namespace Cap75
noncomputable section
set_option autoImplicit false

namespace Wall

private theorem errors {x e d : ℝ} (he : 0 < e)
    (hd : 0 < d) (hd1 : d ≤ 1/10000) (hed : e ≤ d) (he3 : 4*e ≤ d^3)
    (hx : |x| ≤ 20) :
    |actual e x - nominal x| ≤ 21*d ∧
    |first e x - 3*(max x 0)^2| ≤ 61*d ∧
    |second e x - 6*max x 0| ≤ 44*d := by
  let t := actual e x
  let a := t/(t+e)
  let c := t*e/(t+e)^3
  have ht : 0 < t := actual_pos he x
  have ha : 0 ≤ a := (div_pos ht (add_pos ht he)).le
  have ha1 : a ≤ 1 := (div_le_one (add_pos ht he)).mpr (by linarith)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨h₀,h₁,h₄,hc'⟩ := control he ht hd hd1 hed he3 hx (actual_eq he x)
  change |x*a-max x 0| ≤ d at h₁
  change x^4*c ≤ 2*d at h₄
  change e^2*c ≤ e at hc'
  refine ⟨h₀, ?_, ?_⟩
  · have hm : (max x 0)^2 = x*max x 0 := by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, pow_two]
      · simp [max_eq_right h]
    change |(3*x^2+e)*a - 3*(max x 0)^2| ≤ 61*d
    rw [hm]
    calc
      _ = |3*(x*(x*a-max x 0)) + e*a| := by congr 1; ring
      _ ≤ |3*(x*(x*a-max x 0))| + |e*a| := abs_add_le _ _
      _ ≤ 61*d := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
          abs_of_nonneg (mul_nonneg he.le ha)]
        linarith [mul_le_mul hx h₁ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 20),
          mul_le_of_le_one_right he.le ha1]
  · have hp : (3*x^2+e)^2 ≤ 18*x^4+2*e^2 := by
      linarith only [sq_nonneg (3*x^2-e)]
    change |6*x*a + (3*x^2+e)^2*c - 6*max x 0| ≤ 44*d
    calc
      _ = |6*(x*a-max x 0) + (3*x^2+e)^2*c| := by congr 1; ring
      _ ≤ |6*(x*a-max x 0)| + |(3*x^2+e)^2*c| := abs_add_le _ _
      _ ≤ 44*d := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
          abs_of_nonneg (mul_nonneg (sq_nonneg _) hc)]
        linarith [mul_le_mul_of_nonneg_right hp hc]

theorem estimates {x e u : ℝ} (he : 0 < e) (hu : 0 < u) (hs : u ≤ 1/100)
    (he7 : e ≤ u^7) (hx : |x| ≤ 20) :
    |actual e x - nominal x| ≤ u ∧
    |first e x - 3*(max x 0)^2| ≤ u ∧ |second e x - 6*max x 0| ≤ u := by
  have hd := sq_pos_of_pos hu
  have hd1 : u^2 ≤ 1/10000 := by linarith [pow_le_pow_left₀ hu.le hs 2]
  have hed : e ≤ u^2 := he7.trans (pow_le_pow_of_le_one hu.le (by linarith) (by decide))
  have he3 : 4*e ≤ (u^2)^3 := by
    linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hu.le 6)]
  obtain ⟨h₀,h₁,h₂⟩ := errors he hd hd1 hed he3 hx
  have hd' : 100*u^2 ≤ u := by linarith [mul_le_mul_of_nonneg_right hs hu.le]
  exact ⟨by linarith, by linarith, by linarith⟩

end Wall

private theorem eta_le_seventh : eta ≤ tiny^7 :=
  eta_small.le.trans (pow_le_pow_of_le_one tiny_pos.le (tiny_small.trans (by norm_num)) (by decide))

theorem stretch_close {Y : ℝ} (hY : |Y| ≤ 20) : |stretch true Y - stretch false Y| ≤ tiny :=
  (Wall.estimates eta_pos tiny_pos tiny_small eta_le_seventh hY).1

theorem stretch_deriv_close {Y : ℝ} (hY : |Y| ≤ 20) :
    |deriv (stretch true) Y - deriv (stretch false) Y| ≤ tiny := by
  rw [stretch_deriv, stretch_deriv_nominal]
  exact (Wall.estimates eta_pos tiny_pos tiny_small eta_le_seventh hY).2.1

theorem stretch_second_close {Y : ℝ} (hY : |Y| ≤ 20) :
    |deriv (deriv (stretch true)) Y - deriv (deriv (stretch false)) Y| ≤ tiny := by
  rw [stretch_second, stretch_second_nominal]
  exact (Wall.estimates eta_pos tiny_pos tiny_small eta_le_seventh hY).2.2

end
end Cap75
