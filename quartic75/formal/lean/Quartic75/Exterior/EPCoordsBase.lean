import Quartic75.Exterior.EPData

/-! # Algebraic identities for the peak charts -/
namespace Peak75.Coords
open Quartic75
noncomputable section
set_option autoImplicit false
variable {v u : ℝ}

theorem q_pos : 0 < q := lt_trans (by norm_num) Chart.q_bounds.1
theorem p_pos : 0 < p := lt_trans (by norm_num) Chart.p_bounds.1
theorem c_pos : 0 < c := lt_trans (by norm_num) Chart.rotation_bounds.1
theorem e_pos : 0 < e := lt_trans (by norm_num) Chart.rotation_bounds.2.2.1
theorem a_pos : 0 < a := add_pos_of_pos_of_nonneg p_pos
  (div_nonneg (mul_nonneg q_pos.le (sq_nonneg _)) (sq_nonneg _))

theorem shape (v u : ℝ) : Z v u + u^2 + wSq v u = 1 := by
  unfold Z wSq
  field_simp [q_pos.ne']
  ring

theorem radicand (v u : ℝ) : (q-p)*wSq v u = 1-p+p*Z v u + k v := by
  unfold Z wSq
  field_simp [q_pos.ne']
  ring

theorem Uid (j : Bool) (v u : ℝ) : Aux.U (point j v u).1 (point j v u).2 = u := by
  change c*(c*u+e*W j v u)-e*(-e*u+c*W j v u) = u
  have hr : c^2+e^2 = 1 := Chart.unit_rotation
  linear_combination u*hr

theorem Wid (j : Bool) (v u : ℝ) : Aux.W (point j v u).1 (point j v u).2 = W j v u := by
  change e*(c*u+e*W j v u)+c*(-e*u+c*W j v u) = _
  have hr : c^2+e^2 = 1 := Chart.unit_rotation
  linear_combination W j v u*hr

/-- Completing the square in the wall equation determines its two roots. -/
theorem wall_sq (v : ℝ) : w0 v ^ 2 = wSq v (u0-v) := by
  have ha : a*c^2 = p*c^2+q*e^2 := by unfold a; field_simp [c_pos.ne']
  have hu : u0*(a*c^2) = q*e*d := div_mul_cancel₀ _ (mul_ne_zero a_pos.ne' (pow_ne_zero _ c_pos.ne'))
  have hk : 1-k0 + a*u0^2 = q*d^2/c^2 := by
    unfold k0 u0
    field_simp [a_pos.ne',c_pos.ne']
    linear_combination -q*d^2*ha
  have hk' := (eq_div_iff (pow_ne_zero 2 c_pos.ne')).mp hk
  unfold wSq w0 k
  rw [div_pow,div_eq_div_iff (pow_ne_zero _ c_pos.ne') q_pos.ne']
  linear_combination -(v-u0)^2*ha - 2*(v-u0)*hu - hk'

theorem w_pos (v u : ℝ) : 0 < w v u :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem W_abs (j : Bool) (v u : ℝ) : |W j v u| = w v u := by
  cases j <;> simp [W,sgn,abs_of_pos (w_pos v u)]

theorem stretch_one (b : Bool) : 1/2 ≤ stretch b 1 ∧ stretch b 1 ≤ 2 := by
  have h := abs_le.mp (Center75.stretch_close (Y:=1) (by norm_num))
  have he : stretch false 1 = 1 := by norm_num [stretch_nominal]
  cases b
  · norm_num [he]
  · constructor <;> linarith only [h.1,h.2,tiny_small,he]

end
end Peak75.Coords
