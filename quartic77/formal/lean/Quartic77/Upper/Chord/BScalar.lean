import Quartic77.Flow.CCScalar
import Quartic77.Upper.Chord.BScalarVariation

/-! # Extension of Flow.CCScalar down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider.Scalar

open Function Set Filter MeasureTheory
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

variable {H : Bool → ℝ → ℝ → ℝ} {h s : ℝ}

lemma flat_cont (A : Bounds H) (hh : h ∈ strip) : Continuous (fun t => H false t h) :=
  continuous_iff_continuousAt.mpr (fun t => (A.smooth false t h hh).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

theorem disp_integral (A : Bounds H) (hh : h ∈ launch) :
    disp H h = ∫ s in 0..2*Real.pi, H true s (flow H h s) := by
  have hf : ContinuousOn (fun t => rho * H true t (flow H h t)) times :=
    fun t ht => (continuousAt_const.mul (along A hh ht)).continuousWithinAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => ode A hh (time_segment end_time ht))
    (hf.mono (time_segment end_time)).intervalIntegrable
  rw [initial A hh, intervalIntegral.integral_const_mul] at hd
  unfold disp ret
  rw [← hd, mul_div_cancel_left₀ _ rho_pos.ne']

private def cutoff : ℝ := 1/G^50

private lemma budget : 72*cutoff < 1/G^40 := by
  have h : (72:ℝ) < G^10 := by
    calc
      _ < (10:ℝ)^2 := by norm_num
      _ ≤ G := G_ge _ (by decide)
      _ ≤ G^10 := by simpa only [pow_one] using G_mono (by decide : 1 ≤ 10)
  rw [cutoff,mul_one_div,div_lt_div_iff₀ (pow_pos G_pos _) (pow_pos G_pos _),
    one_mul,show 50 = 10+40 by rfl,pow_add]
  exact mul_lt_mul_of_pos_right h (pow_pos G_pos _)

private lemma deviation {u v : ℝ → ℝ} (hu : ContinuousOn u times) (hv : Continuous v)
    (he : ∀ t ∈ times, |u t - v t| ≤ cutoff) :
    |(∫ t in 0..2*Real.pi, u t) - (∫ t in 0..2*Real.pi, v t)| ≤ cutoff*8 := by
  rw [← intervalIntegral.integral_sub (hu.mono (time_segment end_time)).intervalIntegrable
      (hv.intervalIntegrable _ _)]
  exact integral_bound end_time he

theorem value_error (A : Bounds H) (hh : h ∈ launch) :
    |disp H h - nominal H h| < 1/G^40 := by
  rw [disp_integral A hh, nominal]
  refine (deviation (fun t ht => (along A hh ht).continuousWithinAt)
    (flat_cont A (launch_subset hh)) (fun t ht =>
      A.close t _ h (mem A hh ht) (launch_subset hh) (drift A hh ht))).trans_lt ?_
  have hc : 0 < cutoff := one_div_pos.mpr (pow_pos G_pos _)
  exact (show cutoff*8 ≤ 72*cutoff by linarith only [hc]).trans_lt budget

private lemma coarser : 1/G^40 ≤ 1/G :=
  one_div_le_one_div_of_le G_pos (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))

theorem value_error_le (A : Bounds H) (hh : h ∈ launch) :
    |disp H h - nominal H h| ≤ 1/G :=
  (value_error A hh).le.trans coarser

end
end Center77.Wider.Scalar
