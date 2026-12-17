import Quartic75.Medium.LNData
import Quartic75.Medium.LNStretchAux

/-! # The stretched ordinate on the lower cap -/
namespace Mid75
noncomputable section
set_option autoImplicit false

def stretch (b : Bool) : ℝ → ℝ := if b then Wall.actual eta else Wall.nominal

theorem stretch_pos (Y : ℝ) : 0 < stretch true Y := Wall.actual_pos eta_pos Y

theorem stretch_eq (Y : ℝ) :
    stretch true Y + eta * Real.log (stretch true Y / eta) = Y^3 + eta*Y :=
  Wall.actual_eq eta_pos Y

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
  · exact Wall.nominal_smooth
  · exact Wall.actual_smooth eta_pos

theorem stretch_deriv (Y : ℝ) : deriv (stretch true) Y = Wall.first eta Y :=
  (Wall.actual_D eta_pos Y).deriv

theorem stretch_deriv_pos (Y : ℝ) : 0 < deriv (stretch true) Y := by
  rw [stretch_deriv, Wall.first]
  have he := eta_pos
  have ht := Wall.actual_pos he Y
  positivity

theorem stretch_mono : StrictMono (stretch true) := strictMono_of_deriv_pos stretch_deriv_pos

theorem stretch_second (Y : ℝ) : deriv (deriv (stretch true)) Y = Wall.second eta Y := by
  rw [funext stretch_deriv]
  exact (Wall.first_D eta_pos Y).deriv

theorem stretch_nominal (Y : ℝ) : stretch false Y = (max Y 0)^3 := rfl

theorem stretch_deriv_nominal (Y : ℝ) : deriv (stretch false) Y = 3*(max Y 0)^2 :=
  (Wall.nominal_D Y).deriv

theorem stretch_second_nominal (Y : ℝ) : deriv (deriv (stretch false)) Y = 6*max Y 0 := by
  rw [funext stretch_deriv_nominal]
  exact (Wall.nominal_DD Y).deriv

end
end Mid75
