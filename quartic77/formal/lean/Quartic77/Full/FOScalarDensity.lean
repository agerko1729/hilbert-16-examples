import Quartic77.Full.FOScalarVariation

/-! # Differentiation of the corrected displacement along the scalar trajectory -/
namespace Full77.Scalar
open Function Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

abbrev FN := Bool → ℝ → ℝ → ℝ
variable {H B : FN} {h s : ℝ}

def mult (H : FN) (h s : ℝ) := Real.exp (eps * pathRate H h s)
def moving (H B : FN) (h s : ℝ) := B true s (flow H h s)
def rate (H B : FN) (h s : ℝ) := d2 (B true) s (flow H h s)*mult H h s
def disp (H B : FN) (h : ℝ) := ∫ t in 0..2*Real.pi, moving H B h t
def dispRate (H B : FN) (h : ℝ) := ∫ t in 0..2*Real.pi, rate H B h t

theorem mult_close (A : Bounds H) (hh : h ∈ launch) (hs : s ∈ times) :
    |mult H h s - 1| ≤ 2*tiny := by
  have hv : |pathRate H h s| ≤ M*8 := integral_bound hs (fun t ht => A.slope true t _ (mem A hh ht))
  have hu : |eps*pathRate H h s| ≤ tiny := by
    rw [abs_mul,abs_of_pos eps_pos]
    exact (mul_le_mul_of_nonneg_left hv eps_pos.le).trans (by linarith only [speed,tiny_pos])
  exact (Real.abs_exp_sub_one_le (small_rate hv)).trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem mult_size (A : Bounds H) (hh : h ∈ launch) (hs : s ∈ times) : |mult H h s| ≤ 2 := by
  rw [abs_of_pos (show 0 < mult H h s from Real.exp_pos _)]
  linarith only [(abs_le.mp (mult_close A hh hs)).2,tiny_small]

theorem mult_time (A : Bounds H) (hh : h ∈ launch) (hs : s ∈ times) : ContinuousAt (mult H h) s := by
  have hc : ContinuousOn (fun t => d2 (H true) t (flow H h t)) times :=
    fun _ ht => (along_partial A hh ht).continuousWithinAt
  have hv : HasDerivAt (pathRate H h) (d2 (H true) s (flow H h s)) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.mono (time_segment hs)).intervalIntegrable
      (hc.stronglyMeasurableAtFilter isOpen_Ioo s hs) (along_partial A hh hs)
  exact (continuousAt_const.mul hv.continuousAt).rexp

theorem moving_cont (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) : ContinuousOn (moving H B h) times :=
  fun s hs => ((C.smooth true s _ (mem A hh hs)).continuousAt.comp_of_eq
    (continuousAt_id.prodMk (ode A hh hs).continuousAt) rfl).continuousWithinAt

theorem rate_cont (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) : ContinuousOn (rate H B h) times :=
  fun s hs => (((partial_continuous C true s (mem A hh hs)).comp_of_eq
    (continuousAt_id.prodMk (ode A hh hs).continuousAt) rfl).mul (mult_time A hh hs)).continuousWithinAt

theorem rate_bound (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) (hs : s ∈ times) :
    |rate H B h s| ≤ M*2 := by
  rw [rate,abs_mul]
  exact mul_le_mul (C.slope true s _ (mem A hh hs)) (mult_size A hh hs) (abs_nonneg _) M_pos.le

theorem moving_has (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) (hs : s ∈ times) :
    HasDerivAt (fun x => moving H B x s) (rate H B h s) h :=
  ((vertical C true s (mem A hh hs)).differentiableAt.hasDerivAt).comp h (label_deriv A hh hs)

theorem disp_deriv (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) :
    HasDerivAt (disp H B) (dispRate H B h) h := by
  have hn : launch ∈ 𝓝 h := isOpen_Ioo.mem_nhds hh
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=moving H B) (F':=rate H B) (bound:=fun _ => M*2) hn ?_
    ((moving_cont A C hh).mono (time_segment end_time)).intervalIntegrable
    (((rate_cont A C hh).mono (time_interval end_time)).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with x hx
    exact ((moving_cont A C hx).mono (time_interval end_time)).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall (fun t ht x hx => rate_bound A C hx (time_interval end_time ht))
  · exact Eventually.of_forall (fun t ht x hx => moving_has A C hx (time_interval end_time ht))

theorem dispRate_cont (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) : ContinuousAt (dispRate H B) h := by
  refine intervalIntegral.continuousAt_of_dominated_interval (bound:=fun _ => M*2)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hh] with k hk
    exact ((rate_cont A C hk).mono (time_interval end_time)).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [isOpen_Ioo.mem_nhds hh] with k hk
    exact Eventually.of_forall (fun t ht => rate_bound A C hk (time_interval end_time ht))
  · refine Eventually.of_forall (fun t ht => ?_)
    have hs := time_interval end_time ht
    exact ((partial_continuous C true t (mem A hh hs)).comp_of_eq
      (continuousAt_const.prodMk (label_cont A hh hs)) rfl).mul
      (continuousAt_const.mul (pathRate_cont A hh hs)).rexp

theorem disp_smooth (A : Bounds H) (C : Bounds B) (hh : h ∈ launch) : ContDiffAt ℝ 1 (disp H B) h :=
  smooth_of_deriv hh (fun _ hx => disp_deriv A C hx) (fun _ hx => dispRate_cont A C hx)

end
end Full77.Scalar
