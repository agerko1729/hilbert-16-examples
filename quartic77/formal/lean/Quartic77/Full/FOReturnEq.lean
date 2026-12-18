import Quartic77.Full.FOGauge

/-! # Exact comparison of the scalar return and the integrated test -/
namespace Full77
noncomputable section
open Set MeasureTheory
set_option autoImplicit false

theorem disp_eq {h : ℝ} (hh : h ∈ Scalar.launch) :
    Scalar.disp D F h = (E 0 (Scalar.ret D h)-E 0 h)/(sigma*eps) := by
  have he (t : ℝ) (ht : t ∈ Scalar.times) := E_has (Scalar.mem D_bounds hh ht) (Scalar.ode D_bounds hh ht)
  have hc := (Scalar.moving_cont D_bounds F_bounds hh).mono (Scalar.time_segment Scalar.end_time)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => he t (Scalar.time_segment Scalar.end_time ht))
    (hc.intervalIntegrable.const_mul (sigma*eps))
  rw [intervalIntegral.integral_const_mul,Scalar.initial D_bounds hh] at hf
  have hp := E_period 0 (Scalar.mem D_bounds hh Scalar.end_time)
  rw [zero_add] at hp
  rw [hp] at hf
  apply (eq_div_iff (mul_pos sigma_pos eps_pos).ne').mpr
  rw [mul_comm]
  exact hf

#print axioms disp_eq
end
end Full77
