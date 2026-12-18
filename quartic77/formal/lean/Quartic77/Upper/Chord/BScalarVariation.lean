import Quartic77.Flow.CCScalarVariation
import Quartic77.Upper.Chord.BScalarBase

/-! # Extension of Flow.CCScalarVariation down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider.Scalar

open Function Set Filter MeasureTheory
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

variable {H : Bool → ℝ → ℝ → ℝ} {h k s : ℝ}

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

lemma along (A : Bounds H) (hh : h ∈ launch) (hs : s ∈ times) :
    ContinuousAt (fun t => H true t (flow H h t)) s :=
  (A.smooth true s _ (mem A hh hs)).continuousAt.comp_of_eq
    (continuousAt_id.prodMk (ode A hh hs).continuousAt) rfl

lemma along_partial (A : Bounds H) (hh : h ∈ launch) (hs : s ∈ times) :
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

private lemma sec_cont (A : Bounds H) (hh : h ∈ launch) (hk : k ∈ launch)
    (hne : k ≠ h) : ContinuousOn (sec H h k) times := by
  intro s hs
  exact (((along A hk hs).sub (along A hh hs)).div
    ((ode A hk hs).continuousAt.sub (ode A hh hs).continuousAt)
    (sub_ne_zero.mpr (distinct A hk hh hne hs))).continuousWithinAt

private lemma sec_bound (A : Bounds H) (hh : h ∈ launch) (hk : k ∈ launch)
    (hne : k ≠ h) (hs : s ∈ times) : |sec H h k s| ≤ M := by
  rw [sec,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (distinct A hk hh hne hs)))]
  exact difference A true s (mem A hh hs) (mem A hk hs)

private lemma sec_exp (A : Bounds H) (hh : h ∈ launch) (hk : k ∈ launch)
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

lemma label_bound (A : Bounds H) (hh : h ∈ launch) (hk : k ∈ launch)
    (hs : s ∈ times) : |flow H k s - flow H h s| ≤ Real.exp 1 * |k-h| := by
  by_cases he : k = h
  · simp [he]
  have hb := small_rate (integral_bound hs (fun t ht => sec_bound A hh hk he ht))
  rw [sec_exp A hh hk he hs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hb))
    (abs_nonneg _)

lemma label_cont (A : Bounds H) (hh : h ∈ launch) (hs : s ∈ times) :
    ContinuousAt (fun k => flow H k s) h := by
  have hl : LipschitzOnWith ⟨Real.exp 1,(Real.exp_pos _).le⟩ (fun k => flow H k s) launch :=
    LipschitzOnWith.of_dist_le_mul (fun k hk x hx => label_bound A hx hk hs)
  exact hl.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hh)

end
end Center77.Wider.Scalar
