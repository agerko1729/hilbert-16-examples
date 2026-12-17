import Quartic75.Exterior.EAData
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Scalar motion on either annular component

The Picard fixed point stays in the closed interval of radius `tiny`
around its launch height for the entire turn, with time to spare at
each end. Distinct trajectories cannot intersect.
-/

namespace Annular75.Scalar

open Function Set Filter MeasureTheory
open Center75 (rho rho_pos rho_small)
open scoped Topology Interval NNReal
noncomputable section
set_option autoImplicit false

def strip (j : Bool) := Ioo (57/10:ℝ) (hi j)
def launch (j : Bool) := Ioo (57/10+1/10^6:ℝ) (hi j-1/10^6)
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
end Annular75.Scalar
