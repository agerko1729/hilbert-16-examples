import Quartic75.Exterior.EAScalarBase
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Variation with the initial height

For two distinct solutions the secant slope is continuous throughout the
turn. Their difference satisfies a scalar linear equation with that slope
as coefficient. The exponential formula first gives Lipschitz dependence
on the initial value. Dominated convergence then gives differentiability
and continuity of the multiplier.
-/

namespace Annular75.Scalar

open Function Set Filter MeasureTheory
open Center75 (rho rho_pos rho_small)
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

variable {j : Bool} {H : Bool → ℝ → ℝ → ℝ} {h k s : ℝ}

lemma time_interval (hs : s ∈ times) : uIoc 0 s ⊆ times :=
  uIoc_subset_uIcc.trans (time_segment hs)

lemma integral_bound {w : ℝ → ℝ} {C : ℝ} (hs : s ∈ times)
    (hb : ∀ t ∈ times, |w t| ≤ C) : |∫ t in 0..s, w t| ≤ C * 8 := by
  have hC := (abs_nonneg (w 0)).trans (hb 0 zero_time)
  have h₁ : |s-0| ≤ 8 := abs_le.mpr (by constructor <;> linarith only [hs.1,hs.2])
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := w) (fun t ht => hb t (time_interval hs ht))).trans (mul_le_mul_of_nonneg_left h₁ hC)

lemma small_rate {x : ℝ} (hx : |x| ≤ M * 8) : |rho*x| ≤ 1 := by
  rw [abs_mul, abs_of_pos rho_pos]
  calc
    rho*|x| ≤ rho*(M*8) := mul_le_mul_of_nonneg_left hx rho_pos.le
    _ ≤ 1 := by linarith only [speed,tiny_small]

lemma along (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    ContinuousAt (fun t => H true t (flow H h t)) s :=
  (A.smooth true s _ (mem A hh hs)).continuousAt.comp_of_eq
    (continuousAt_id.prodMk (ode A hh hs).continuousAt) rfl

lemma along_partial (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    ContinuousAt (fun t => d2 (H true) t (flow H h t)) s :=
  (partial_continuous A true s (mem A hh hs)).comp_of_eq
    (continuousAt_id.prodMk (ode A hh hs).continuousAt) rfl

private lemma endpoint {w r : ℝ → ℝ} (hs : s ∈ times)
    (hr : ContinuousOn r times)
    (hw : ∀ t ∈ times, HasDerivAt w (rho * w t * r t) t) :
    w s = w 0 * Real.exp (rho * ∫ t in 0..s, r t) := by
  let J := fun v => ∫ t in 0..v, r t
  let V := fun t => w t * Real.exp (-(rho * J t))
  have hd : ∀ t ∈ uIcc 0 s, HasDerivAt V 0 t := by
    intro t ht
    have ht' := time_segment hs ht
    have hJ : HasDerivAt J (r t) t := intervalIntegral.integral_hasDerivAt_right
      (hr.mono (time_segment ht')).intervalIntegrable
      (hr.stronglyMeasurableAtFilter isOpen_Ioo t ht')
      (hr.continuousAt (isOpen_Ioo.mem_nhds ht'))
    convert (hw t ht').mul ((hJ.const_mul rho).neg.exp) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0 : ℝ)) hd intervalIntegrable_const
  have e : V s = V 0 := sub_eq_zero.mp (by simpa using h.symm)
  simp only [V, J, intervalIntegral.integral_same, mul_zero, Real.exp_zero,
    div_one, Real.exp_neg, ← div_eq_mul_inv] at e
  exact (div_eq_iff (Real.exp_ne_zero _)).mp e

private def sec (H : Bool → ℝ → ℝ → ℝ) (h k s : ℝ) :=
  (H true s (flow H k s) - H true s (flow H h s)) / (flow H k s - flow H h s)

private lemma sec_cont (A : Bounds j H) (hh : h ∈ (launch j)) (hk : k ∈ (launch j))
    (hne : k ≠ h) : ContinuousOn (sec H h k) times := by
  intro s hs
  exact (((along A hk hs).sub (along A hh hs)).div
    ((ode A hk hs).continuousAt.sub (ode A hh hs).continuousAt)
    (sub_ne_zero.mpr (distinct A hk hh hne hs))).continuousWithinAt

private lemma sec_bound (A : Bounds j H) (hh : h ∈ (launch j)) (hk : k ∈ (launch j))
    (hne : k ≠ h) (hs : s ∈ times) : |sec H h k s| ≤ M := by
  rw [sec,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (distinct A hk hh hne hs)))]
  exact difference A true s (mem A hh hs) (mem A hk hs)

private lemma sec_exp (A : Bounds j H) (hh : h ∈ (launch j)) (hk : k ∈ (launch j))
    (hne : k ≠ h) (hs : s ∈ times) :
    flow H k s - flow H h s = (k-h) * Real.exp (rho * ∫ t in 0..s, sec H h k t) := by
  let w := fun t => flow H k t - flow H h t
  have hw : ∀ t ∈ times, HasDerivAt w (rho * w t * sec H h k t) t := by
    intro t ht
    have hn := sub_ne_zero.mpr (distinct A hk hh hne ht)
    have he : rho * w t * sec H h k t = rho * H true t (flow H k t) -
        rho * H true t (flow H h t) := by
      unfold w sec
      rw [mul_assoc,mul_div_cancel₀ _ hn,mul_sub]
    rw [he]
    exact (ode A hk ht).sub (ode A hh ht)
  simpa only [w,initial A hh,initial A hk] using endpoint hs (sec_cont A hh hk hne) hw

lemma label_bound (A : Bounds j H) (hh : h ∈ (launch j)) (hk : k ∈ (launch j))
    (hs : s ∈ times) : |flow H k s - flow H h s| ≤ Real.exp 1 * |k-h| := by
  by_cases he : k = h
  · simp [he]
  have hb := small_rate (integral_bound hs (fun t ht => sec_bound A hh hk he ht))
  rw [sec_exp A hh hk he hs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hb))
    (abs_nonneg _)

lemma label_cont (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    ContinuousAt (fun k => flow H k s) h := by
  have hl : LipschitzOnWith ⟨Real.exp 1,(Real.exp_pos _).le⟩ (fun k => flow H k s) (launch j) :=
    LipschitzOnWith.of_dist_le_mul (fun k hk x hx => label_bound A hx hk hs)
  exact hl.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hh)

def pathRate (H : Bool → ℝ → ℝ → ℝ) (h s : ℝ) :=
  ∫ t in 0..s, d2 (H true) t (flow H h t)

private lemma near_ne (hh : h ∈ (launch j)) : ∀ᶠ k in 𝓝[≠] h, k ∈ (launch j) ∧ k ≠ h :=
  Eventually.and (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hh)) self_mem_nhdsWithin

private lemma sec_lim (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    Tendsto (fun k => sec H h k s) (𝓝[≠] h) (𝓝 (d2 (H true) s (flow H h s))) := by
  have ht : Tendsto (fun k => flow H k s) (𝓝[≠] h) (𝓝[≠] (flow H h s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(label_cont A hh hs).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [near_ne hh] with k hk
    exact distinct A hk.1 hh hk.2 hs
  have hd := (vertical A true s (mem A hh hs)).differentiableAt.hasDerivAt
  simpa only [slope_def_field,Function.comp_def,sec,d2] using hd.tendsto_slope.comp ht

private lemma integral_lim (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    Tendsto (fun k => ∫ t in 0..s, sec H h k t) (𝓝[≠] h) (𝓝 (pathRate H h s)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [near_ne hh] with k hk
    exact ((sec_cont A hh hk.1 hk.2).mono (time_interval hs)).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [near_ne hh] with k hk
    exact Eventually.of_forall (fun t ht => sec_bound A hh hk.1 hk.2 (time_interval hs ht))
  · exact Eventually.of_forall (fun t ht => sec_lim A hh (time_interval hs ht))

/-- The variational exponential at any fixed angular time. -/
theorem label_deriv (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    HasDerivAt (fun k => flow H k s) (Real.exp (rho * pathRate H h s)) h := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := ((integral_lim A hh hs).const_mul rho).rexp
  apply ht.congr'
  filter_upwards [near_ne hh] with k hk
  rw [slope_def_field,sec_exp A hh hk.1 hk.2 hs,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hk.2)]

lemma pathRate_cont (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    ContinuousAt (fun k => pathRate H k s) h := by
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hh] with k hk
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    intro t ht
    exact (along_partial A hk (time_interval hs ht)).continuousWithinAt
  · filter_upwards [isOpen_Ioo.mem_nhds hh] with k hk
    exact Eventually.of_forall (fun t ht => A.slope true t _ (mem A hk (time_interval hs ht)))
  · refine Eventually.of_forall (fun t ht => ?_)
    have ht' := time_interval hs ht
    exact (partial_continuous A true t (mem A hh ht')).comp_of_eq
      (continuousAt_const.prodMk (label_cont A hh ht')) rfl

lemma smooth_of_deriv {f g : ℝ → ℝ} (hh : h ∈ (launch j))
    (hd : ∀ x ∈ (launch j), HasDerivAt f (g x) x)
    (hc : ∀ x ∈ (launch j), ContinuousAt g x) : ContDiffAt ℝ 1 f h := by
  have hsm : ContDiffOn ℝ 1 f (launch j) := by
    rw [contDiffOn_one_iff_derivWithin (show UniqueDiffOn ℝ (launch j) from isOpen_Ioo.uniqueDiffOn)]
    constructor
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · have hcg : ContinuousOn g (launch j) := fun x hx => (hc x hx).continuousWithinAt
      exact hcg.congr (fun x hx => (hd x hx).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn x hx))
  exact hsm.contDiffAt (isOpen_Ioo.mem_nhds hh)

theorem label_smooth (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    ContDiffAt ℝ 1 (fun k => flow H k s) h :=
  smooth_of_deriv hh (fun _ hk => label_deriv A hk hs)
    (fun _ hk => (continuousAt_const.mul (pathRate_cont A hk hs)).rexp)

theorem ret_smooth (A : Bounds j H) (hh : h ∈ (launch j)) : ContDiffAt ℝ 1 (ret H) h :=
  label_smooth A hh end_time

theorem ret_deriv (A : Bounds j H) (hh : h ∈ (launch j)) :
    HasDerivAt (ret H) (Real.exp (rho * pathRate H h (2*Real.pi))) h :=
  label_deriv A hh end_time

theorem ret_pos (A : Bounds j H) (hh : h ∈ (launch j)) : 0 < deriv (ret H) h := by
  rw [(ret_deriv A hh).deriv]
  exact Real.exp_pos _

end
end Annular75.Scalar
