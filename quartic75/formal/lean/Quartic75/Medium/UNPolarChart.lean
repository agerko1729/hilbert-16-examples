import Quartic75.Medium.UNPolarBase
import Quartic75.Medium.UNShapeBase
import Quartic75.Medium.UNEnergyCtrl

/-! # Regularity of upper polar coordinates on the physical tile -/
namespace Mid75.Upper
noncomputable section
open Real Function Set
set_option autoImplicit false

theorem A_continuous (b : Bool) : Continuous (uncurry (A b)) := by
  let x := fun p : ℝ × ℝ => p.2 * sin p.1
  let y := fun p : ℝ × ℝ => 63/100 + p.2 * cos p.1
  have hx : Continuous x := by unfold x; fun_prop
  have hy : Continuous y := by unfold y; fun_prop
  have ht := (stretch_smooth b).continuous.comp hy
  exact (((Energy.continuous b).comp (hx.prodMk ht)).add ht).sub
    ((hy.pow 3).add (continuous_const.mul hy))

private theorem radial_aux {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) (s : ℝ) :
    Continuous (f s) :=
  hf.comp (show Continuous (fun r : ℝ => (s,r)) by fun_prop)

theorem Polar.radial_cont (b : Bool) (s : ℝ) : Continuous (A b s) :=
  radial_aux (A_continuous b) s

variable {b : Bool} {s r : ℝ}
local notation "X" => r * Real.sin s
local notation "Y" => 63/100 + r * Real.cos s
local notation "t₀" => stretch b Y
local notation "J" => Icc (1/100:ℝ) 6

theorem A_stretch_deriv (hr : r ∈ J) :
    |deriv (stretch b) (63/100+r*cos s)| ≤ 10000 :=
  (Mid75.Polar.size ((Shape.Y_bound hr).trans (by norm_num))).2

theorem A_smooth_of_tile (ht : tile X t₀) : ContDiffAt ℝ 2 (uncurry (A b)) (s,r) :=
  Polar.smooth (Energy.smooth ht)

theorem A_r_of_tile (ht : tile X t₀) :
    d2 (A b) s r =
      d1 (B b) X t₀*sin s + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  Polar.radial ((Energy.smooth ht).differentiableAt (by norm_num))

theorem A_s_of_tile (ht : tile X t₀) :
    d1 (A b) s r =
      d1 (B b) X t₀*(r*cos s) + ((d2 (B b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-r*sin s) :=
  Polar.angular ((Energy.smooth ht).differentiableAt (by norm_num))

end
end Mid75.Upper
