import Quartic77.Flow.CCPolarChart
import Quartic77.Upper.Chord.BShapeBase

/-! # Extension of Flow.CCPolarChart down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
noncomputable section
open Real Function Set
set_option autoImplicit false

theorem A_continuous (j b : Bool) : Continuous (uncurry (A j b)) := by
  let x := fun p : ℝ × ℝ => p.2 * sin p.1
  let y := fun p : ℝ × ℝ => offset j + p.2 * cos p.1
  have hx : Continuous x := by unfold x; fun_prop
  have hy : Continuous y := by unfold y; fun_prop
  have ht := (stretch_smooth b).continuous.comp hy
  exact (((Energy.continuous j b).comp (hx.prodMk ht)).add ht).sub
    ((hy.pow 3).add (continuous_const.mul hy))

private theorem radial_aux {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) (s : ℝ) :
    Continuous (f s) :=
  hf.comp (show Continuous (fun r : ℝ => (s,r)) by fun_prop)

theorem Polar.radial_cont (j b : Bool) (s : ℝ) : Continuous (A j b s) :=
  radial_aux (A_continuous j b) s

variable {j b : Bool} {s r : ℝ}
local notation "X" => r * Real.sin s
local notation "Y" => offset j + r * Real.cos s
local notation "t₀" => stretch b Y
local notation "J" => Icc (1/10^4042:ℝ) 6

theorem Shape.stretch_d_pair {y : ℝ} (hy : |y| ≤ 7) :
    PairBound (2*tiny) 200 (deriv (stretch true) y) (deriv (stretch false) y) := by
  have hc := stretch_deriv_close (hy.trans (by norm_num : (7:ℝ) ≤ 20))
  have hh : |deriv (stretch false) y| ≤ 147 := by
    rw [stretch_deriv_nominal, abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (le_max_right y 0) (max_le (le_of_abs_le hy) (by norm_num)) 2
    linarith
  refine ⟨?_, by linarith only [hh], by linarith only [hc,tiny_pos]⟩
  linarith only [hc,hh,tiny_small,abs_sub_abs_le_abs_sub (deriv (stretch true) y) (deriv (stretch false) y)]

theorem A_stretch_deriv (hr : r ∈ J) :
    |deriv (stretch b) (offset j+r*cos s)| ≤ 10000 := by
  have h := Shape.stretch_d_pair (Shape.Y_bound (j := j) (s := s) hr)
  cases b
  · exact h.right.trans (by norm_num)
  · exact h.left.trans (by norm_num)

theorem A_smooth_of_tile (ht : tile j X t₀) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  Polar.smooth (Energy.smooth ht)

theorem A_r_of_tile (ht : tile j X t₀) :
    d2 (A j b) s r =
      d1 (B j b) X t₀*sin s + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*cos s :=
  Polar.radial ((Energy.smooth ht).differentiableAt (by norm_num))

theorem A_s_of_tile (ht : tile j X t₀) :
    d1 (A j b) s r =
      d1 (B j b) X t₀*(r*cos s) + ((d2 (B j b) X t₀+1)*deriv (stretch b) Y -
        (3*Y^2 + et b))*(-r*sin s) :=
  Polar.angular ((Energy.smooth ht).differentiableAt (by norm_num))

end
end Center77.Wider
