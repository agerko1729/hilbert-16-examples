import Quartic75.Flow.LMStretch
import Quartic75.Medium.LNStretchBase
import Quartic75.Medium.LNStretchBounds

/-! # Uniform value and derivative estimates on the wall chart -/
namespace Mid75
noncomputable section
set_option autoImplicit false

namespace Wall

export Cap75.Wall (estimates)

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
end Mid75
