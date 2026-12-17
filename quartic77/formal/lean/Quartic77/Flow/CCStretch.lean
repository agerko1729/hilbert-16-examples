import Quartic77.Flow.CCData
import Quartic75.Flow.LMStretch
/-! # A common ordinate on both sides of the cut -/
namespace Center77
noncomputable section
set_option autoImplicit false

def stretch (b : Bool) : ℝ → ℝ := if b then Cap75.Wall.actual eta else Cap75.Wall.nominal

theorem stretch_pos (Y : ℝ) : 0 < stretch true Y := Cap75.Wall.actual_pos eta_pos Y

theorem stretch_eq (Y : ℝ) :
    stretch true Y + eta * Real.log (stretch true Y / eta) = Y^3 + eta*Y :=
  Cap75.Wall.actual_eq eta_pos Y

theorem stretch_unique {Y t : ℝ} (hp : 0 < t)
    (h : t + eta * Real.log (t / eta) = Y^3 + eta*Y) : t = stretch true Y := by
  have mono : StrictMonoOn (fun z : ℝ => z + eta * Real.log (z / eta)) (Set.Ioi 0) := by
    intro u hu v hv huv
    exact add_lt_add_of_lt_of_le huv (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hu eta_pos) (div_le_div_of_nonneg_right huv.le eta_pos.le))
      eta_pos.le)
  exact mono.injOn hp (stretch_pos Y) (h.trans (stretch_eq Y).symm)

theorem stretch_smooth (b : Bool) : ContDiff ℝ 2 (stretch b) := by
  cases b
  · exact Cap75.Wall.nominal_smooth
  · exact Cap75.Wall.actual_smooth eta_pos

theorem stretch_deriv (Y : ℝ) : deriv (stretch true) Y = Cap75.Wall.first eta Y :=
  (Cap75.Wall.actual_D eta_pos Y).deriv

theorem stretch_deriv_pos (Y : ℝ) : 0 < deriv (stretch true) Y := by
  rw [stretch_deriv, Cap75.Wall.first]
  have he := eta_pos
  have ht := Cap75.Wall.actual_pos he Y
  positivity

theorem stretch_mono : StrictMono (stretch true) := strictMono_of_deriv_pos stretch_deriv_pos

theorem stretch_second (Y : ℝ) : deriv (deriv (stretch true)) Y = Cap75.Wall.second eta Y := by
  rw [funext stretch_deriv]
  exact (Cap75.Wall.first_D eta_pos Y).deriv

theorem stretch_nominal (Y : ℝ) : stretch false Y = (max Y 0)^3 := rfl

theorem stretch_deriv_nominal (Y : ℝ) : deriv (stretch false) Y = 3*(max Y 0)^2 :=
  (Cap75.Wall.nominal_D Y).deriv

theorem stretch_second_nominal (Y : ℝ) : deriv (deriv (stretch false)) Y = 6*max Y 0 := by
  rw [funext stretch_deriv_nominal]
  exact (Cap75.Wall.nominal_DD Y).deriv

private theorem eta_le_seventh : eta ≤ tiny^7 :=
  eta_small.le.trans (pow_le_pow_of_le_one tiny_pos.le (tiny_small.trans (by norm_num)) (by decide))

theorem stretch_close {Y : ℝ} (hY : |Y| ≤ 20) : |stretch true Y - stretch false Y| ≤ tiny :=
  (Cap75.Wall.estimates eta_pos tiny_pos tiny_small eta_le_seventh hY).1

theorem stretch_deriv_close {Y : ℝ} (hY : |Y| ≤ 20) :
    |deriv (stretch true) Y - deriv (stretch false) Y| ≤ tiny := by
  rw [stretch_deriv, stretch_deriv_nominal]
  exact (Cap75.Wall.estimates eta_pos tiny_pos tiny_small eta_le_seventh hY).2.1

theorem stretch_second_close {Y : ℝ} (hY : |Y| ≤ 20) :
    |deriv (deriv (stretch true)) Y - deriv (deriv (stretch false)) Y| ≤ tiny := by
  rw [stretch_second, stretch_second_nominal]
  exact (Cap75.Wall.estimates eta_pos tiny_pos tiny_small eta_le_seventh hY).2.2

end
end Center77
