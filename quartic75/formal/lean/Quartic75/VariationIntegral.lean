import Quartic75.Variation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Differentiating the line integral on a family of level curves

The time variable is the first coordinate. The second is the energy
label. Compactness gives the domination for differentiation under the
integral. The derivative in the time variable integrates to zero on
a closed family. This leaves the integral of the exterior derivative
contracted with any normal of unit energy derivative.
-/

noncomputable section
namespace Quartic75.Variation

open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology Interval

def cylinder (a b : ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc a b

def lineIntegral (Θ : Form) (z : Plane → Plane) (F : ℝ) :=
  ∫ t in (0 : ℝ)..1, pull Θ z horizontal (t,F)

lemma pull_smooth {Θ : Form} {z : Plane → Plane} {p : Plane}
    (hz : ContDiffAt ℝ 2 z p) (ht : ContDiffAt ℝ 1 Θ (z p)) (u : Plane) :
    ContDiffAt ℝ 1 (pull Θ z u) p := by
  have hu : ContDiffAt ℝ 1 (fun q => fderiv ℝ z q u) p :=
    (hz.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact (ht.comp p (hz.of_le (by norm_num))).clm_apply hu

lemma partial_continuous {A : Plane → ℝ} {p : Plane}
    (ha : ContDiffAt ℝ 1 A p) (u : Plane) :
    ContinuousAt (fun q => fderiv ℝ A q u) p :=
  (ha.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

private lemma slice_continuous {A : Plane → ℝ} {F : ℝ}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt A (t,F)) :
    ContinuousOn (fun t => A (t,F)) (Icc 0 1) := by
  intro t ht
  exact ((ha t ht).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

/-- Differentiate under the time integral on the interior of the range of labels. -/
lemma slice_integral_deriv {A : Plane → ℝ} {a b F : ℝ}
    (ha : ∀ p ∈ cylinder a b, ContDiffAt ℝ 1 A p) (hf : F ∈ Ioo a b) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, A (t,x))
      (∫ t in (0 : ℝ)..1, fderiv ℝ A (t,F) vertical) F := by
  let H := fun p => fderiv ℝ A p vertical
  have hH : ContinuousOn H (cylinder a b) :=
    fun p hp => (partial_continuous (ha p hp) vertical).continuousWithinAt
  have hc : IsCompact (cylinder a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hm⟩ := hc.exists_bound_of_continuousOn hH
  have hA (x : ℝ) (hx : x ∈ Icc a b) : ContinuousOn (fun t => A (t,x)) (Icc 0 1) :=
    slice_continuous (fun t ht => (ha _ ⟨ht,hx⟩).continuousAt)
  have hf' := Ioo_subset_Icc_self hf
  have h' : ContinuousOn (fun t => H (t,F)) (Icc 0 1) :=
    slice_continuous (fun t ht => partial_continuous (ha _ ⟨ht,hf'⟩) vertical)
  have hs : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hn : Icc a b ∈ 𝓝 F := Icc_mem_nhds hf.1 hf.2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => A (t,x)) (F' := fun x t => H (t,x)) (bound := fun _ => M)
    hn ?_ ((hA F hf').intervalIntegrable_of_Icc zero_le_one)
    ((h'.mono hs).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with x hx
    exact ((hA x hx).mono hs).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall (fun t ht x hx => hm (t,x) ⟨hs ht,hx⟩)
  · refine Eventually.of_forall (fun t ht x hx => ?_)
    exact ((ha (t,x) ⟨hs ht,hx⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

lemma joined_pull {Θ : Form} {z y : Plane → Plane} {F : ℝ}
    (h₀ : DifferentiableAt ℝ z (0,F)) (h₁ : DifferentiableAt ℝ y (1,F))
    (hc : ∀ᶠ x in 𝓝 F, z (0,x) = y (1,x)) :
    pull Θ z vertical (0,F) = pull Θ y vertical (1,F) := by
  have h (z : Plane → Plane) (t : ℝ) (ht : DifferentiableAt ℝ z (t,F)) :
      HasDerivAt (fun x => z (t,x)) (fderiv ℝ z (t,F) vertical) F :=
    ht.hasFDerivAt.comp_hasDerivAt F ((hasDerivAt_const F t).prodMk (hasDerivAt_id' F))
  have e := (h z 0 h₀).unique ((h y 1 h₁).congr_of_eventuallyEq hc)
  rw [pull, pull, e, hc.self_of_nhds]

lemma label_pull {E : Plane → ℝ} {z : Plane → Plane} {p : Plane}
    (hz : DifferentiableAt ℝ z p) (he : DifferentiableAt ℝ E (z p))
    (hl : ∀ᶠ q in 𝓝 p, E (z q) = q.2) (u : Plane) :
    pull (fderiv ℝ E) z u p = u.2 := by
  have e := (he.hasFDerivAt.comp p hz.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq hl)
  exact congrArg (fun f : Covector => f u) e

def shape (Θ : Form) (z : Plane → Plane) (p : Plane) :=
  D Θ (z p) (fderiv ℝ z p vertical) (fderiv ℝ z p horizontal)

/-- Differentiate a moving arc with both endpoint terms retained. -/
theorem arc_deriv {Θ : Form} {z : Plane → Plane} {a b F : ℝ}
    (hz : ∀ p ∈ cylinder a b, ContDiffAt ℝ 2 z p)
    (ht : ∀ p ∈ cylinder a b, ContDiffAt ℝ 1 Θ (z p)) (hf : F ∈ Ioo a b) :
    HasDerivAt (lineIntegral Θ z)
      ((∫ t in (0 : ℝ)..1, shape Θ z (t,F)) + pull Θ z vertical (1,F)
        - pull Θ z vertical (0,F)) F := by
  have hp (u : Plane) (p : Plane) (h : p ∈ cylinder a b) :=
    pull_smooth (hz p h) (ht p h) u
  have hd := slice_integral_deriv (hp horizontal) hf
  have hf' := Ioo_subset_Icc_self hf
  have hs (t : ℝ) (h : t ∈ Icc 0 1) : (t,F) ∈ cylinder a b := ⟨h,hf'⟩
  let G := fun (u v : Plane) (t : ℝ) => fderiv ℝ (pull Θ z u) (t,F) v
  have hg (u v : Plane) : IntervalIntegrable (G u v) volume 0 1 := by
    have hc : ContinuousOn (G u v) (Icc 0 1) :=
      slice_continuous (fun t h => partial_continuous (hp u (t,F) (hs t h)) v)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have eq : (∫ t in (0 : ℝ)..1, shape Θ z (t,F)) =
      ∫ t in (0 : ℝ)..1, G horizontal vertical t - G vertical horizontal t := by
    apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le zero_le_one] at h
    exact (pull_comm (hz (t,F) (hs t h))
      ((ht (t,F) (hs t h)).differentiableAt (by norm_num)) vertical horizontal).symm
  have htime : (∫ t in (0 : ℝ)..1, G vertical horizontal t) =
      pull Θ z vertical (1,F) - pull Θ z vertical (0,F) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => pull Θ z vertical (t,F)) _ (hg vertical horizontal)
    intro t h
    rw [uIcc_of_le zero_le_one] at h
    exact ((hp vertical (t,F) (hs t h)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t F))
  rw [eq, intervalIntegral.integral_sub (hg _ _) (hg _ _), htime]
  have e (x y z : ℝ) : x - (y - z) + y - z = x := by ring
  rw [e]
  exact hd

/-- On level arcs the area term uses any normal of unit energy derivative. -/
lemma shape_level {E : Plane → ℝ} {Θ : Form} {z : Plane → Plane} {p N : Plane}
    (hz : DifferentiableAt ℝ z p) (he : DifferentiableAt ℝ E (z p))
    (hl : ∀ᶠ q in 𝓝 p, E (z q) = q.2) (hn : fderiv ℝ E (z p) N = 1) :
    shape Θ z p = D Θ (z p) N (fderiv ℝ z p horizontal) := by
  have h₀ := label_pull hz he hl horizontal
  have h₁ := label_pull hz he hl vertical
  unfold shape
  rw [D_dual Θ _ _ N _ _ hn h₀]
  change pull (fderiv ℝ E) z vertical p * _ = _
  rw [h₁, show vertical.2 = 1 from rfl, one_mul]

/-- On a segment of a fixed line both partial derivatives are parallel,
so its area term vanishes. -/
lemma shape_line {Θ : Form} {z : Plane → Plane} {p v : Plane}
    (ht : ∃ a : ℝ, fderiv ℝ z p horizontal = a • v)
    (hu : ∃ b : ℝ, fderiv ℝ z p vertical = b • v) :
    shape Θ z p = 0 := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hu
  rw [shape, ha, hb, D_coord]
  change (b*v.1 * (a*v.2) - b*v.2 * (a*v.1)) * _ = _
  ring

/-- Any finite family of oriented arcs joined into closed contours.
The permutation pairs each terminal point with its successor's initial point. -/
theorem contour_deriv {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    {Θ : Form} {z : ι → Plane → Plane} {a b F : ℝ}
    (hz : ∀ i p, p ∈ cylinder a b → ContDiffAt ℝ 2 (z i) p)
    (ht : ∀ i p, p ∈ cylinder a b → ContDiffAt ℝ 1 Θ (z i p))
    (hf : F ∈ Ioo a b)
    (hc : ∀ i, ∀ᶠ x in 𝓝 F, z (next i) (0,x) = z i (1,x)) :
    HasDerivAt (fun x => ∑ i, lineIntegral Θ (z i) x)
      (∑ i, ∫ t in (0 : ℝ)..1, shape Θ (z i) (t,F)) F := by
  have he (i : ι) : pull Θ (z (next i)) vertical (0,F) = pull Θ (z i) vertical (1,F) := by
    exact joined_pull ((hz _ _ ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hf⟩).differentiableAt
      (by norm_num)) ((hz _ _ ⟨⟨zero_le_one, le_rfl⟩, Ioo_subset_Icc_self hf⟩).differentiableAt
      (by norm_num)) (hc i)
  have h : (∑ i, pull Θ (z i) vertical (1,F)) = ∑ i, pull Θ (z i) vertical (0,F) := by
    simp_rw [← he]
    exact Equiv.sum_comp next (fun i => pull Θ (z i) vertical (0,F))
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => arc_deriv (hz i) (ht i) hf)
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h, add_sub_cancel_right] using hd

/-- The actual energy displacement is the path integral multiplied by σ. -/
theorem passage_value {E : Plane → ℝ} {Θ : Form} {σ F : ℝ} {z : Plane → Plane}
    (hz : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 z (t,F))
    (he : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ E (z (t,F)))
    (ht : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ Θ (z (t,F)))
    (hm : ∀ t ∈ Icc 0 1, pull (eqForm E Θ σ) z horizontal (t,F) = 0) :
    E (z (1,F)) - E (z (0,F)) = σ * lineIntegral Θ z F := by
  let f := fun t => E (z (t,F))
  let g := fun t => σ * pull Θ z horizontal (t,F)
  have hc : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.mul (slice_continuous
      (fun t h => (pull_hasFDerivAt (hz t h) (ht t h) horizontal).continuousAt))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f (g t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t h
    have hh : HasDerivAt f (pull (fderiv ℝ E) z horizontal (t,F)) t :=
      (he t h).hasFDerivAt.comp_hasDerivAt t (((hz t h).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
          (hasDerivAt_const t F)))
    have eq := hm t h
    change pull (fderiv ℝ E) z horizontal (t,F) - g t = 0 at eq
    rwa [sub_eq_zero.mp eq] at hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simpa only [f, g, lineIntegral, intervalIntegral.integral_const_mul] using hh.symm

end Quartic75.Variation
