import Quartic75.Medium.MCData
import Quartic75.Medium.LNPolarDeriv
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Moving endpoints in the chord integral

A primitive with a fixed base point lets us take the two partial
derivatives separately. To estimate the second partial we first
change the parameter in the integrand and then change the endpoint.
This uses only the pure second derivative in the parameter.
-/

namespace MidChord
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Moving
open Mid75 (d1 d2 d1_has d2_has d2_smooth)
open Function

variable {x y b c : ℝ}

structure Bounds (F : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ {x b}, x ∈ domain → b ∈ right → ContDiffAt ℝ 2 (uncurry F) (x,b)
  value : ∀ {x b}, x ∈ domain → b ∈ right → |F x b| ≤ 10^12
  first : ∀ {x b}, x ∈ domain → b ∈ right → |d1 F x b| ≤ 10^20
  second : ∀ {x b}, x ∈ domain → b ∈ right → |d2 F x b| ≤ 10^20
  twice : ∀ {x b}, x ∈ domain → b ∈ right → |d2 (d2 F) x b| ≤ 10^32

variable {F : ℝ → ℝ → ℝ}

def base : ℝ := 4/1000
lemma base_mem : base ∈ domain := by norm_num [base,domain]

def J (F : ℝ → ℝ → ℝ) (x b : ℝ) := ∫ t in base..x, F t b

lemma xcont (B : Bounds F) (hb : b ∈ right) : ContinuousOn (fun x => F x b) domain :=
  fun _ hx => ((B.smooth hx hb).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

lemma dcont (B : Bounds F) (hb : b ∈ right) : ContinuousOn (fun x => d2 F x b) domain :=
  fun _ hx => ((d2_smooth (B.smooth hx hb)).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

lemma integrable {g : ℝ → ℝ} (hg : ContinuousOn g domain) (hx : x ∈ domain) (hy : y ∈ domain) :
    IntervalIntegrable g volume x y :=
  (hg.mono (ordConnected_Ioo.uIcc_subset hx hy)).intervalIntegrable

lemma split (hb : ContinuousOn (fun t => F t b) domain) (hx : x ∈ domain) (hy : y ∈ domain) :
    J F x b - J F y b = ∫ t in y..x, F t b := by
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (integrable hb base_mem hy) (integrable hb hy hx)
  exact sub_eq_iff_eq_add'.mpr eq.symm

lemma estimate {g : ℝ → ℝ} {C : ℝ} (hb : ∀ t ∈ domain, |g t| ≤ C)
    (hx : x ∈ domain) (hy : y ∈ domain) :
    |∫ t in y..x, g t| ≤ C * |x-y| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f := g)
    (fun _ ht => hb _ (ordConnected_Ioo.uIcc_subset hy hx (uIoc_subset_uIcc ht)))

lemma mvt {g : ℝ → ℝ} {S : Set ℝ} {C : ℝ} (hS : Convex ℝ S)
    (hd : ∀ t ∈ S, DifferentiableAt ℝ g t) (hb : ∀ t ∈ S, |deriv g t| ≤ C)
    (hx : x ∈ S) (hy : y ∈ S) : |g x - g y| ≤ C * |x-y| :=
  Convex.norm_image_sub_le_of_norm_deriv_le hd hb hS hy hx

lemma change (B : Bounds F) (hx : x ∈ domain) (hy : y ∈ domain)
    (hb : b ∈ right) (hc : c ∈ right) :
    |F x b - F y c| ≤ 10^20 * |x-y| + 10^20 * |b-c| := by
  apply (abs_sub_le _ (F y b) _).trans
  apply add_le_add
  · exact mvt (g := fun t => F t b) (convex_Ioo _ _)
      (fun _ ht => (d1_has ((B.smooth ht hb).differentiableAt (by norm_num))).differentiableAt)
      (fun _ ht => B.first ht hb) hx hy
  · exact mvt (g := F y) (convex_Ioo _ _)
      (fun _ ht => (d2_has ((B.smooth hy ht).differentiableAt (by norm_num))).differentiableAt)
      (fun _ ht => B.second hy ht) hb hc

lemma change_J (B : Bounds F) (hx : x ∈ domain) (hy : y ∈ domain)
    (hb : b ∈ right) (hc : c ∈ right) :
    |J (d2 F) x b - J (d2 F) y c| ≤ 10^20 * |x-y| + 10^32 * |b-c| := by
  apply (abs_sub_le _ (J (d2 F) y b) _).trans
  apply add_le_add
  · rw [split (dcont B hb) hx hy]
    exact estimate (fun _ ht => B.second ht hb) hx hy
  · have ht (z : ℝ) (hz : z ∈ domain) : |d2 F z b - d2 F z c| ≤ 10^32 * |b-c| :=
      mvt (g := d2 F z) (convex_Ioo _ _)
        (fun _ hu => (d2_has (d2_smooth (B.smooth hz hu)).differentiableAt_one).differentiableAt)
        (fun _ hu => B.twice hz hu) hb hc
    have hd : |y-base| ≤ 1 := by
      rw [abs_le,base]
      constructor <;> linarith only [hy.1,hy.2]
    unfold J
    rw [← intervalIntegral.integral_sub (integrable (dcont B hb) base_mem hy)
      (integrable (dcont B hc) base_mem hy)]
    exact (estimate ht hy base_mem).trans (mul_le_of_le_one_right (by positivity) hd)

lemma continuous_J (B : Bounds F) (hx : x ∈ domain) (hb : b ∈ right) :
    ContinuousAt (uncurry (J (d2 F))) (x,b) := by
  have hl : LipschitzOnWith ⟨10^20 + 10^32,by positivity⟩
      (uncurry (J (d2 F))) (domain ×ˢ right) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨u,v⟩ huv ⟨z,w⟩ hzw
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    refine (change_J B huv.1 hzw.1 huv.2 hzw.2).trans ?_
    let D := max |u-z| |v-w|
    calc
      _ ≤ 10^20 * D + 10^32 * D := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = (10^20 + 10^32)*D := (add_mul _ _ _).symm
  exact hl.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx,hb⟩)

lemma xder (B : Bounds F) (hx : x ∈ domain) (hb : b ∈ right) :
    HasDerivAt (fun t => J F t b) (F x b) x := by
  have hc := xcont B hb
  exact intervalIntegral.integral_hasDerivAt_right (integrable hc base_mem hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

lemma bder (B : Bounds F) (hx : x ∈ domain) (hb : b ∈ right) :
    HasDerivAt (J F x) (J (d2 F) x b) b := by
  have hn : right ∈ 𝓝 b := isOpen_Ioo.mem_nhds hb
  have hs : uIoc base x ⊆ domain := uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset base_mem hx)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b t => F t b) (F' := fun b t => d2 F t b) (bound := fun _ => 10^20)
    hn ?_ (integrable (xcont B hb) base_mem hx)
    (((dcont B hb).mono hs).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hn] with c hc
    exact ((xcont B hc).mono hs).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall (fun _ ht _ hc => B.second (hs ht) hc)
  · exact Eventually.of_forall (fun _ ht _ hc =>
      d2_has ((B.smooth (hs ht) hc).differentiableAt (by norm_num)))

/-- Differentiate the primitive at a moving endpoint. -/
theorem endpoint (B : Bounds F) {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d b)
    (hx : u b ∈ domain) (hb : b ∈ right) :
    HasDerivAt (fun t => J F (u t) t) (d * F (u b) b + J (d2 F) (u b) b) b := by
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  let dx := fun x b => L (F x b)
  let db := fun x b => L (J (d2 F) x b)
  have hn : ∀ᶠ p in 𝓝 (u b,b), p ∈ domain ×ˢ right :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx,hb⟩
  have hd : HasStrictFDerivAt (uncurry (J F)) ((dx (u b) b).coprod (db (u b) b)) (u b,b) := by
    refine hasStrictFDerivAt_uncurry_coprod (u := (u b,b)) (f := J F) (f₁ := dx) (f₂ := db)
      ?_ ?_ ?_ ?_
    · exact hn.mono (fun _ hp => (xder B hp.1 hp.2).hasFDerivAt)
    · exact hn.mono (fun _ hp => (bder B hp.1 hp.2).hasFDerivAt)
    · exact L.continuous.continuousAt.comp_of_eq (B.smooth hx hb).continuousAt rfl
    · exact L.continuous.continuousAt.comp_of_eq (continuous_J B hx hb) rfl
  have he := hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (u t,t)) b (hu.prodMk (hasDerivAt_id' b))
  apply he.congr_deriv
  change d * F (u b) b + 1 * J (d2 F) (u b) b = _
  rw [one_mul]

/-- Lipschitz estimate for the derivative at a moving endpoint. -/
theorem endpoint_error (B : Bounds F) {e d : ℝ} (hb : b ∈ right) (hc : c ∈ right)
    (hx : x ∈ domain) (hy : y ∈ domain) (hd : |d| ≤ 10)
    (hxy : |x-y| ≤ 10*|b-c|) (hde : |d-e| ≤ 10^8*|b-c|) :
    |(d * F x b + J (d2 F) x b) - (e * F y c + J (d2 F) y c)| ≤ 10^34 * |b-c| := by
  have h₁ := change B hx hy hb hc
  have h₂ := change_J B hx hy hb hc
  have hp : |d * F x b - e * F y c| ≤ 10 * |F x b-F y c| + |d-e| * 10^12 := by
    rw [show d * F x b - e * F y c = d * (F x b-F y c) + (d-e) * F y c by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (B.value hy hc) (abs_nonneg _))
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  linarith only [h₁,h₂,hp,hxy,hde,abs_nonneg (b-c)]

end Moving

end
end MidChord
