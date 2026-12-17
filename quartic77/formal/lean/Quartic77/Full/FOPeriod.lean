import Quartic77.Full.FOPair
import Quartic77.Full.FOFormCtrl

/-! # Equality of the angular and projective tests on the full ovals -/
namespace Full77
noncomputable section
open Quartic77.Fixed MeasureTheory Function Set
set_option autoImplicit false
local notation "π" => Real.pi
variable {h : ℝ} (hh : h ∈ strip)
include hh

theorem half_integral : (∫ t in (0:ℝ)..2*π, F false t h) = ∫ t in (0:ℝ)..π, paired t h := by
  have hc := COne.cont (F_bounds.smooth false) hh
  have hs : Continuous (fun t => F false (t+π) h) := hc.comp (continuous_id.add continuous_const)
  have hp := paired_cont hh
  have he (t : ℝ) : rate t h = F false t h+F false (t+π) h-paired t h := by
    linarith only [pair_id t hh]
  have hr : Continuous (fun t => rate t h) := by
    simp_rw [he]
    exact (hc.add hs).sub hp
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => rate_der t hh)
    (hr.intervalIntegrable (μ:=volume) 0 π)
  have hz : compensator π h = compensator 0 h := by simpa only [zero_add] using compensator_half 0 hh
  rw [hz,sub_self] at hv
  have he' : (∫ t in (0:ℝ)..π, F false t h+F false (t+π) h) = ∫ t in (0:ℝ)..π, paired t h+rate t h :=
    intervalIntegral.integral_congr (fun t _ => pair_id t hh)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hr.intervalIntegrable _ _),hv,add_zero,
    intervalIntegral.integral_comp_add_right (fun t => F false t h) π,zero_add,←two_mul,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at he'
  exact he'

theorem period_eq : (∫ t in (0:ℝ)..2*π, F false t h) = period h := by
  rw [half_integral hh,period]
  have hc : ContinuousOn (fun t : ℝ => 2/(1+t^2)) (uIcc (-1:ℝ) 1) := by
    exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => (show 0 < (1:ℝ)+t^2 by positivity).ne')).continuousOn
  have he := intervalIntegral.integral_comp_mul_deriv' (fun s _ => phase_der s) hc
    (paired_cont hh).continuousOn
  rw [phase_left,phase_right] at he
  rw [←he]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [comp_apply,←(phase_der t).deriv]
  exact Reparam.pair t hh (odd (phase t) h)

theorem nominal_eq : Scalar.nominal F h = period h := period_eq hh

#print axioms nominal_eq
end
end Full77
