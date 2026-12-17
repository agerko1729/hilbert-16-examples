import Quartic77.Exterior.AnnularTile
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAScalarBase, EAScalarVariation, EAScalar. -/

/-!
# Scalar motion on either annular component

The Picard fixed point stays in the closed interval of radius `tiny`
around its launch height for the entire turn, with time to spare at
each end. Distinct trajectories cannot intersect.
-/

namespace Annular77.Scalar

open Function Set Filter MeasureTheory
open Center77 (rho rho_pos rho_small)
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

def strip (j : Bool) := Ioo (554/100:ℝ) (hi j)
def launch (j : Bool) := Ioo (554/100+1/10^6:ℝ) (hi j-1/10^6)
def times := Ioo (-1 : ℝ) 8

structure Bounds (j : Bool) (H : Bool → ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ b s h, h ∈ (strip j) → ContDiffAt ℝ 1 (uncurry (H b)) (s,h)
  size : ∀ b s h, h ∈ (strip j) → |H b s h| ≤ G^90
  slope : ∀ b s h, h ∈ (strip j) → |d2 (H b) s h| ≤ G^90
  close : ∀ s x y, x ∈ (strip j) → y ∈ (strip j) → |x-y| ≤ tiny →
    |H true s x - H false s y| ≤ 1/G^50
  closeSlope : ∀ s x y, x ∈ (strip j) → y ∈ (strip j) → |x-y| ≤ tiny →
    |d2 (H true) s x - d2 (H false) s y| ≤ 1/G^50

def orbit (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = h ∧ ∀ s ∈ times, |u s - h| ≤ tiny ∧ HasDerivAt u (rho * H true s (u s)) s

def flow (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) : ℝ → ℝ := Classical.epsilon (orbit H h)
def ret (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) := flow H h (2*Real.pi)
def nominal (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) := ∫ s in 0..2*Real.pi, H false s h
def disp (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) := (ret H h - h) / rho

variable {j : Bool} {H : Bool → ℝ → ℝ → ℝ} {h k s : ℝ}

lemma zero_time : (0:ℝ) ∈ times := by norm_num [times]
lemma end_time : 2*Real.pi ∈ times := by
  constructor <;> linarith only [Real.pi_pos, Real.pi_lt_four]

lemma time_segment (hs : s ∈ times) : uIcc 0 s ⊆ times :=
  ordConnected_Ioo.uIcc_subset zero_time hs

lemma near_strip (hh : h ∈ (launch j)) (he : |k - h| ≤ tiny) : k ∈ (strip j) := by
  have ht : tiny ≤ 1/10^6 := tiny_le 6 (by decide)
  rcases abs_le.mp (he.trans ht) with ⟨hl,hu⟩
  constructor <;> linarith only [hl,hu,hh.1,hh.2]

lemma launch_subset : (launch j) ⊆ (strip j) :=
  fun _ hh => near_strip hh (by simpa using tiny_pos.le)

def M : ℝ := G^90
lemma M_pos : 0 < M := pow_pos G_pos _
lemma tiny_M : tiny*M ≤ 1 := by
  have h := suppressed (m := 90) (n := 0) (by decide)
  rw [pow_zero,div_one,mul_comm] at h
  exact h

lemma rho_four : rho ≤ tiny^4 :=
  rho_small.le.trans (pow_le_pow_of_le_one tiny_pos.le (tiny_small.trans (by norm_num)) (by decide))

lemma speed : rho*M ≤ tiny/10 := by
  have h : rho ≤ tiny^3 :=
    rho_four.trans (pow_le_pow_of_le_one tiny_pos.le (tiny_small.trans (by norm_num)) (by decide))
  calc
    rho*M ≤ tiny^3*M := mul_le_mul_of_nonneg_right h M_pos.le
    _ = tiny^2*(tiny*M) := by ring
    _ ≤ tiny^2 := mul_le_of_le_one_right (sq_nonneg _) tiny_M
    _ ≤ tiny/10 := by nlinarith only [tiny_pos,tiny_small]

lemma vertical (A : Bounds j H) (b : Bool) (s : ℝ) (hh : h ∈ (strip j)) :
    HasDerivAt (H b s) (fderiv ℝ (uncurry (H b)) (s,h) (0,1)) h :=
  ((A.smooth b s h hh).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    h ((hasDerivAt_const h s).prodMk (hasDerivAt_id' h))

lemma partial_continuous (A : Bounds j H) (b : Bool) (s : ℝ) (hh : h ∈ (strip j)) :
    ContinuousAt (uncurry (d2 (H b))) (s,h) := by
  have hc : ContinuousAt (fun p => fderiv ℝ (uncurry (H b)) p (0,1)) (s,h) :=
    ((A.smooth b s h hh).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hh)] with p hp
  exact (vertical A b p.1 hp).deriv

lemma difference (A : Bounds j H) (b : Bool) (s : ℝ) (hh : h ∈ (strip j)) (hk : k ∈ (strip j)) :
    |H b s k - H b s h| ≤ M * |k - h| := by
  have hd : ∀ x ∈ (strip j), DifferentiableAt ℝ (H b s) x :=
    fun x hx => (vertical A b s hx).differentiableAt
  have hb : ∀ x ∈ (strip j), ‖deriv (H b s) x‖ ≤ M := fun x hx => A.slope b s x hx
  exact Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Ioo _ _) hh hk

lemma lipschitz (A : Bounds j H) (s : ℝ) :
    LipschitzOnWith 1 (fun x => rho * H true s x) (strip j) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos rho_pos]
  calc
    _ ≤ rho*(M*|x-y|) := mul_le_mul_of_nonneg_left (difference A true s hy hx) rho_pos.le
    _ = (rho*M)*|x-y| := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (speed.trans (by linarith only [tiny_small]))

/-- The differential Picard-Lindelöf theorem with the range of the fixed
point retained. It suffices to use the fixed point in `ODE.FunSpace`. -/
private lemma picard {f : ℝ → ℝ → ℝ} {v w : ℝ} {t₀ : Icc v w} {a L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ h a 0 L K) :
    ∃ u : ℝ → ℝ, u t₀ = h ∧ ∀ s ∈ Ioo v w,
      u s ∈ Metric.closedBall h a ∧ HasDerivAt u (f s (u s)) s := by
  open ODE in
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀],
    fun t ht => ⟨α.compProj_mem_closedBall hf.mul_max_le, ?_⟩⟩
  apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds ht.1 ht.2)
  have hd := hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    h (Ioo_subset_Icc_self ht)
  apply hd.congr_of_mem _ (Ioo_subset_Icc_self ht)
  intro s hs
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem hs, FunSpace.next_apply]

theorem exists_orbit (A : Bounds j H) (hh : h ∈ (launch j)) : ∃ u, orbit H h u := by
  let t₀ : Icc (-1:ℝ) 8 := ⟨0, by norm_num⟩
  let a : ℝ≥0 := ⟨tiny,tiny_pos.le⟩
  let L : ℝ≥0 := ⟨tiny/10,div_nonneg tiny_pos.le (by norm_num)⟩
  have hsub : Metric.closedBall h a ⊆ (strip j) := by
    intro k hk
    apply near_strip hh
    exact hk
  have hf : IsPicardLindelof (fun s k => rho * H true s k) t₀ h a 0 L 1 := by
    refine ⟨fun s _ => (lipschitz A s).mono hsub, ?_, ?_, ?_⟩
    · intro x hx t _
      exact (continuousAt_const.mul
        ((A.smooth true t x (hsub hx)).continuousAt.comp_of_eq
          (continuousAt_id.prodMk continuousAt_const) rfl)).continuousWithinAt
    · intro t _ x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos rho_pos]
      exact (mul_le_mul_of_nonneg_left (A.size true t x (hsub hx)) rho_pos.le).trans speed
    · change tiny/10 * max (8-0) (0-(-1)) ≤ tiny - 0
      rw [max_eq_left (by norm_num)]
      linarith only [tiny_pos]
  obtain ⟨u,h₀,hu⟩ := picard hf
  exact ⟨u,h₀,fun s hs => ⟨(hu s hs).1, (hu s hs).2⟩⟩

lemma is_orbit (A : Bounds j H) (hh : h ∈ (launch j)) : orbit H h (flow H h) :=
  Classical.epsilon_spec (exists_orbit A hh)

theorem initial (A : Bounds j H) (hh : h ∈ (launch j)) : flow H h 0 = h := (is_orbit A hh).1

theorem drift (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    |flow H h s - h| ≤ tiny := ((is_orbit A hh).2 s hs).1

theorem mem (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    flow H h s ∈ (strip j) := near_strip hh (drift A hh hs)

theorem ode (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) :
    HasDerivAt (flow H h) (rho * H true s (flow H h s)) s := ((is_orbit A hh).2 s hs).2

theorem unique (A : Bounds j H) (hh : h ∈ (launch j)) (hs : s ∈ times) {u : ℝ → ℝ}
    (hu : ∀ t ∈ times, HasDerivAt u (rho * H true t (u t)) t ∧ u t ∈ (strip j))
    (he : flow H h s = u s) : EqOn (flow H h) u times :=
  ODE_solution_unique_of_mem_Ioo (fun t _ => lipschitz A t) hs
    (fun _ ht => ⟨ode A hh ht,mem A hh ht⟩) hu he

lemma distinct (A : Bounds j H) (hh : h ∈ (launch j)) (hk : k ∈ (launch j))
    (hne : h ≠ k) (hs : s ∈ times) : flow H h s ≠ flow H k s := by
  intro he
  have e := unique A hh hs (fun _ ht => ⟨ode A hk ht,mem A hk ht⟩) he zero_time
  rw [initial A hh,initial A hk] at e
  exact hne e

end
end Annular77.Scalar

/-!
# Variation with the initial height

For two distinct solutions the secant slope is continuous throughout the
turn. Their difference satisfies a scalar linear equation with that slope
as coefficient. The exponential formula first gives Lipschitz dependence
on the initial value. Dominated convergence then gives differentiability
and continuity of the multiplier.
-/

namespace Annular77.Scalar

open Function Set Filter MeasureTheory
open Center77 (rho rho_pos rho_small)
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
end Annular77.Scalar

/-!
# Scalar displacement and derivative estimates

The fundamental theorem of calculus gives the exact displacement divided
by the fixed rate. The variational formula controls its derivative with
a quadratic remainder from the exponential. Both estimates compare with
the nominal integral at the original launch height.
-/

namespace Annular77.Scalar

open Function Set Filter MeasureTheory
open Center77 (rho rho_pos rho_small)
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

variable {j : Bool} {H : Bool → ℝ → ℝ → ℝ} {h s : ℝ}

def nominalRate (H : Bool → ℝ → ℝ → ℝ) (h : ℝ) :=
  ∫ t in 0..2*Real.pi, d2 (H false) t h

lemma flat_cont (A : Bounds j H) (hh : h ∈ (strip j)) : Continuous (fun t => H false t h) :=
  continuous_iff_continuousAt.mpr (fun t => (A.smooth false t h hh).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

lemma flat_partial (A : Bounds j H) (hh : h ∈ (strip j)) : Continuous (fun t => d2 (H false) t h) :=
  continuous_iff_continuousAt.mpr (fun t => (partial_continuous A false t hh).comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl)

theorem nominal_deriv (A : Bounds j H) (hh : h ∈ (launch j)) :
    HasDerivAt (nominal H) (nominalRate H h) h := by
  have hh' := launch_subset hh
  have hn : (strip j) ∈ 𝓝 h := isOpen_Ioo.mem_nhds hh'
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => H false t x) (F' := fun x t => d2 (H false) t x)
    (bound := fun _ => M) hn ?_ ((flat_cont A hh').intervalIntegrable _ _)
    (flat_partial A hh').aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with x hx
    exact (flat_cont A hx).aestronglyMeasurable
  · exact Eventually.of_forall (fun t _ x hx => A.slope false t x hx)
  · exact Eventually.of_forall (fun t _ x hx => (vertical A false t hx).differentiableAt.hasDerivAt)

lemma nominalRate_cont (A : Bounds j H) (hh : h ∈ (launch j)) : ContinuousAt (nominalRate H) h := by
  have hh' := launch_subset hh
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hh'] with k hk
    exact (flat_partial A hk).aestronglyMeasurable
  · filter_upwards [isOpen_Ioo.mem_nhds hh'] with k hk
    exact Eventually.of_forall (fun t _ => A.slope false t k hk)
  · exact Eventually.of_forall (fun t _ => (partial_continuous A false t hh').comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl)

theorem nominal_smooth (A : Bounds j H) (hh : h ∈ (launch j)) : ContDiffAt ℝ 1 (nominal H) h :=
  smooth_of_deriv hh (fun _ hx => nominal_deriv A hx) (fun _ hx => nominalRate_cont A hx)

theorem disp_smooth (A : Bounds j H) (hh : h ∈ (launch j)) : ContDiffAt ℝ 1 (disp H) h :=
  ((ret_smooth A hh).sub contDiffAt_id).div_const rho

theorem disp_deriv (A : Bounds j H) (hh : h ∈ (launch j)) :
    HasDerivAt (disp H) ((Real.exp (rho * pathRate H h (2*Real.pi)) - 1)/rho) h :=
  ((ret_deriv A hh).sub (hasDerivAt_id' h)).div_const rho

theorem disp_integral (A : Bounds j H) (hh : h ∈ (launch j)) :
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

theorem value_error (A : Bounds j H) (hh : h ∈ (launch j)) :
    |disp H h - nominal H h| < 1/G^40 := by
  rw [disp_integral A hh, nominal]
  refine (deviation (fun t ht => (along A hh ht).continuousWithinAt)
    (flat_cont A (launch_subset hh)) (fun t ht =>
      A.close t _ h (mem A hh ht) (launch_subset hh) (drift A hh ht))).trans_lt ?_
  have hc : 0 < cutoff := one_div_pos.mpr (pow_pos G_pos _)
  exact (show cutoff*8 ≤ 72*cutoff by linarith only [hc]).trans_lt budget

private lemma exponential_error {x : ℝ} (hx : |x| ≤ M*8) :
    |(Real.exp (rho*x)-1)/rho - x| ≤ 64*cutoff := by
  have he : (Real.exp (rho*x)-1)/rho - x = (Real.exp (rho*x)-1-rho*x)/rho := by
    field_simp [rho_pos.ne']
  have hr : |(Real.exp (rho*x)-1)/rho - x| ≤ rho*x^2 := by
    rw [he,abs_div,abs_of_pos rho_pos,div_le_iff₀ rho_pos]
    exact (Real.abs_exp_sub_one_sub_id_le (small_rate hx)).trans_eq (by ring)
  have hs : x^2 ≤ (M*8)^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have ht : tiny^2 ≤ cutoff :=
    (show tiny^2 ≤ tiny by nlinarith only [tiny_pos,tiny_small]).trans
      (one_div_le_one_div_of_le (pow_pos G_pos 50) (G_mono (by decide : 50 ≤ 240)))
  calc
    _ ≤ rho*x^2 := hr
    _ ≤ tiny^4*(M*8)^2 := mul_le_mul rho_four hs (sq_nonneg _) (pow_nonneg tiny_pos.le _)
    _ = 64*tiny^2*(tiny*M)^2 := by ring
    _ ≤ 64*tiny^2 := mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg tiny))
      (pow_le_one₀ (mul_nonneg tiny_pos.le M_pos.le) tiny_M)
    _ ≤ 64*cutoff := mul_le_mul_of_nonneg_left ht (by norm_num)

theorem slope_error (A : Bounds j H) (hh : h ∈ (launch j)) :
    |deriv (disp H) h - deriv (nominal H) h| < 1/G^40 := by
  rw [(disp_deriv A hh).deriv,(nominal_deriv A hh).deriv]
  let J := pathRate H h (2*Real.pi)
  have hj : |J| ≤ M*8 := integral_bound end_time (fun t ht => A.slope true t _ (mem A hh ht))
  have hd : |J - nominalRate H h| ≤ cutoff*8 :=
    deviation (fun t ht => (along_partial A hh ht).continuousWithinAt)
      (flat_partial A (launch_subset hh)) (fun t ht =>
        A.closeSlope t _ h (mem A hh ht) (launch_subset hh) (drift A hh ht))
  calc
    _ ≤ |(Real.exp (rho*J)-1)/rho - J| + |J-nominalRate H h| := abs_sub_le _ _ _
    _ ≤ 64*cutoff + cutoff*8 := add_le_add (exponential_error hj) hd
    _ = 72*cutoff := by ring
    _ < _ := budget

theorem deriv_error (A : Bounds j H) (hh : h ∈ (launch j)) :
    |deriv (disp H) h - deriv (nominal H) h| < 1/G^40 :=
  slope_error A hh

private lemma coarser : 1/G^40 ≤ 1/G :=
  one_div_le_one_div_of_le G_pos (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))

theorem value_error_le (A : Bounds j H) (hh : h ∈ (launch j)) :
    |disp H h - nominal H h| ≤ 1/G :=
  (value_error A hh).le.trans coarser

theorem slope_error_le (A : Bounds j H) (hh : h ∈ (launch j)) :
    |deriv (disp H) h - deriv (nominal H) h| ≤ 1/G :=
  (slope_error A hh).le.trans coarser

end
end Annular77.Scalar
