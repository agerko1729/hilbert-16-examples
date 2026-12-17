import Quartic75.Full.FOScalarDensity

/-!
# Uniform approximation of the corrected displacement

The motion has rate ε, while the corrected energy has rate σε.
Integrating its normalized density along the moving trajectory
and differentiating with the label multiplier avoids cancellation
in the return difference.
-/
namespace Full75.Scalar

open Function Set Filter MeasureTheory
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

variable {H : Bool → ℝ → ℝ → ℝ} {h s : ℝ}

def nominalRate (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) :=
  ∫ t in 0..2*Real.pi, d2 (H false) t h

lemma flat_cont (A : Bounds H) (hh : h ∈ strip) : Continuous (fun t => H false t h) :=
  continuous_iff_continuousAt.mpr (fun t => (A.smooth false t h hh).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

lemma flat_partial (A : Bounds H) (hh : h ∈ strip) : Continuous (fun t => d2 (H false) t h) :=
  continuous_iff_continuousAt.mpr (fun t => (partial_continuous A false t hh).comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

theorem nominal_deriv (A : Bounds H) (hh : h ∈ launch) :
    HasDerivAt (nominal H) (nominalRate H h) h := by
  have hh' := launch_subset hh
  have hn : strip ∈ 𝓝 h := isOpen_Ioo.mem_nhds hh'
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => H false t x) (F' := fun x t => d2 (H false) t x)
    (bound := fun _ => M) hn ?_ ((flat_cont A hh').intervalIntegrable _ _)
    (flat_partial A hh').aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with x hx
    exact (flat_cont A hx).aestronglyMeasurable
  · exact Eventually.of_forall (fun t _ x hx => A.slope false t x hx)
  · exact Eventually.of_forall (fun t _ x hx => (vertical A false t hx).differentiableAt.hasDerivAt)

lemma nominalRate_cont (A : Bounds H) (hh : h ∈ launch) : ContinuousAt (nominalRate H) h := by
  have hh' := launch_subset hh
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hh'] with k hk
    exact (flat_partial A hk).aestronglyMeasurable
  · filter_upwards [isOpen_Ioo.mem_nhds hh'] with k hk
    exact Eventually.of_forall (fun t _ => A.slope false t k hk)
  · exact Eventually.of_forall (fun t _ => (partial_continuous A false t hh').comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl)

theorem nominal_smooth (A : Bounds H) (hh : h ∈ launch) : ContDiffAt ℝ 1 (nominal H) h :=
  smooth_of_deriv hh (fun _ hx => nominal_deriv A hx) (fun _ hx => nominalRate_cont A hx)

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
    (he : ∀ t ∈ times, |u t - v t| ≤ 3*cutoff) :
    |(∫ t in 0..2*Real.pi, u t) - (∫ t in 0..2*Real.pi, v t)| ≤ 3*cutoff*8 := by
  rw [← intervalIntegral.integral_sub (hu.mono (time_segment end_time)).intervalIntegrable
      (hv.intervalIntegrable _ _)]
  exact integral_bound end_time he

variable {B : FN}

private lemma cpos : 0 < cutoff := one_div_pos.mpr (pow_pos G_pos _)

theorem value_error (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) :
    |disp H B h - nominal B h| < 1/G^40 := by
  have hu : ∀ t ∈ times, |moving H B h t - B false t h| ≤ 3*cutoff := fun t ht =>
    (C.close t _ h (mem A hh ht) (launch_subset hh) (drift A hh ht)).trans
      (show cutoff ≤ 3*cutoff by linarith only [cpos])
  have hv := deviation (moving_cont A C hh) (flat_cont C (launch_subset hh)) hu
  exact hv.trans_lt ((show 3*cutoff*8 ≤ 72*cutoff by linarith only [cpos]).trans_lt budget)

private lemma point_error (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) (hs : s ∈ times) :
    |rate H B h s - d2 (B false) s h| ≤ 3*cutoff := by
  let a := d2 (B true) s (flow H h s)
  let b := d2 (B false) s h
  have hb : |a-b| ≤ cutoff := C.closeSlope s _ h (mem A hh hs) (launch_subset hh) (drift A hh hs)
  have hq : M*tiny ≤ cutoff := suppressed (m:=90) (n:=50) (by decide)
  have hu : |a| ≤ M := C.slope true s _ (mem A hh hs)
  have he : |a*(mult H h s-1)| ≤ M*(2*tiny) := by
    rw [abs_mul]
    exact mul_le_mul hu (mult_close A hh hs) (abs_nonneg _) M_pos.le
  change |a*mult H h s-b| ≤ _
  rw [show a*mult H h s-b = a*(mult H h s-1)+(a-b) by ring]
  exact (abs_add_le _ _).trans (by linarith only [he,hq,hb])

theorem slope_error (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) :
    |deriv (disp H B) h - deriv (nominal B) h| < 1/G^40 := by
  rw [(disp_deriv A C hh).deriv,(nominal_deriv C hh).deriv]
  have hv := deviation (rate_cont A C hh) (flat_partial C (launch_subset hh))
    (fun _ ht => point_error A C hh ht)
  exact hv.trans_lt ((show 3*cutoff*8 ≤ 72*cutoff by linarith only [cpos]).trans_lt budget)

end
end Full75.Scalar
