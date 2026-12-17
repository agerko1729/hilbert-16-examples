import Quartic75.Medium.LNPolarBase
import Quartic75.Medium.LNEnergyDiff
import Quartic75.Medium.LNStretch

/-! # The polar chart lies in the tile of the deficit estimates -/
namespace Mid75
noncomputable section
open Real Function Set
set_option autoImplicit false

variable {b : Bool} {s r : ℝ}
local notation "X" => r * Real.sin s
local notation "Y" => r * Real.cos s
local notation "t₀" => stretch b Y
local notation "J" => Icc (1/100:ℝ) 19

namespace Polar

theorem et_small (b : Bool) : |et b| ≤ tiny := by
  cases b
  · simpa [et] using tiny_pos.le
  · change |eta| ≤ tiny
    rw [abs_of_pos eta_pos]
    calc
      _ ≤ tiny^100 := eta_small.le
      _ ≤ tiny^1 := pow_le_pow_of_le_one tiny_pos.le (tiny_small.trans (by norm_num)) (by decide)
      _ = _ := pow_one _

theorem t_error {y : ℝ} (hy : |y| ≤ 20) : |stretch b y - (max y 0)^3| ≤ tiny := by
  cases b
  · simpa only [stretch_nominal,sub_self,abs_zero] using tiny_pos.le
  · exact stretch_close hy

theorem dt_error {y : ℝ} (hy : |y| ≤ 20) :
    |deriv (stretch b) y - 3*(max y 0)^2| ≤ tiny := by
  rw [← stretch_deriv_nominal]
  cases b
  · simpa only [sub_self,abs_zero] using tiny_pos.le
  · exact stretch_deriv_close hy

theorem component {w : ℝ} (hr : |r| ≤ 20) (hw : |w| ≤ 1) : |r*w| ≤ 20 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hr

theorem size {y : ℝ} (hy : |y| ≤ 20) :
    |stretch b y| ≤ 10000 ∧ |deriv (stretch b) y| ≤ 10000 := by
  have hmax : max y 0 ≤ 20 := max_le ((le_abs_self y).trans hy) (by norm_num)
  have hn : 0 ≤ max y 0 := le_max_right _ _
  have h₁ := abs_le.mp (t_error (b := b) hy)
  have h₂ := abs_le.mp (dt_error (b := b) hy)
  constructor
  · rw [abs_le]
    constructor
    · linarith only [h₁.1,tiny_small,pow_nonneg hn 3]
    · linarith only [h₁.2,tiny_small,pow_le_pow_left₀ hn hmax 3]
  · rw [abs_le]
    constructor
    · linarith only [h₂.1,tiny_small,pow_nonneg hn 2]
    · linarith only [h₂.2,tiny_small,pow_le_pow_left₀ hn hmax 2]

theorem rad (hr : r ∈ J) : |r| ≤ 20 :=
  abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩

theorem polar_tile (hr : |r| ≤ 20) : tile X t₀ :=
  ⟨component hr (abs_sin_le_one _), (size (component hr (abs_cos_le_one _))).1⟩

end Polar

theorem A_tile (hr : r ∈ J) : tile X t₀ := Polar.polar_tile (Polar.rad hr)

theorem A_stretch_deriv (hr : r ∈ J) : |deriv (stretch b) Y| ≤ 10000 :=
  (Polar.size (Polar.component (Polar.rad hr) (abs_cos_le_one _))).2

theorem A_smooth (hr : r ∈ J) : ContDiffAt ℝ 2 (uncurry (A b)) (s,r) :=
  Polar.smooth (Energy.smooth (A_tile hr))

theorem A_r (hr : r ∈ J) :
    d2 (A b) s r =
      d1 (B b) X t₀*sin s + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  Polar.radial ((Energy.smooth (A_tile hr)).differentiableAt (by norm_num))

theorem A_s (hr : r ∈ J) :
    d1 (A b) s r =
      d1 (B b) X t₀*(r*cos s) + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-r*sin s) :=
  Polar.angular ((Energy.smooth (A_tile hr)).differentiableAt (by norm_num))

end
end Mid75
