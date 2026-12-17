import Quartic77.Model.Brackets
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Analytic.Order

/-!
# Stability under errors in value and slope

Only the endpoints require value estimates. The slope comparison
allows a positive rescaling and is needed only at actual zeros.
-/

namespace Quartic77.Tangency
open Set Filter SignType

/-- Positive derivative at every zero excludes two successive zeros.
No sign information on the derivative away from the zeros is needed. -/
private theorem no_pair {f : ℝ → ℝ} {x y : ℝ} (h : x < y)
    (hc : ContinuousOn f (Icc x y)) (hx : f x = 0) (hy : f y = 0)
    (hd : ∀ z ∈ Icc x y, f z = 0 → 0 < deriv f z) : False := by
  have e := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd x ⟨le_rfl,h.le⟩ hx) hx
  obtain ⟨l,r,hlr,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  obtain ⟨u,hxu,hu⟩ := exists_between (lt_min hlr.2 h)
  have huy := hu.trans_le (min_le_right _ _)
  have hpos : 0 < f u := by
    have hs := hh ⟨hlr.1.trans hxu,hu.trans_le (min_le_left _ _)⟩
    change sign (f u) = sign (u-x) at hs
    exact sign_eq_one_iff.mp (hs.trans (sign_pos (sub_pos.mpr hxu)))
  let T := Icc u y ∩ f ⁻¹' {0}
  have ht : IsCompact T := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc hxu.le le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  have hyT : y ∈ T := ⟨⟨huy.le,le_rfl⟩,hy⟩
  obtain ⟨z,⟨hz,hz0⟩,hmin⟩ := ht.exists_isLeast ⟨y,hyT⟩
  change f z = 0 at hz0
  have huz : u < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have e' := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd z ⟨hxu.le.trans hz.1,hz.2⟩ hz0) hz0
  obtain ⟨l',r',hlr',hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp e'
  obtain ⟨v,hv,hvz⟩ := exists_between (max_lt hlr'.1 huz)
  have huv := lt_of_le_of_lt (le_max_right _ _) hv
  have hneg : f v < 0 := by
    have hs := hh' ⟨lt_of_le_of_lt (le_max_left _ _) hv,hvz.trans hlr'.2⟩
    change sign (f v) = sign (v-z) at hs
    exact sign_eq_neg_one_iff.mp (hs.trans (sign_neg (sub_neg.mpr hvz)))
  have hc' := hc.mono (Icc_subset_Icc hxu.le (hvz.le.trans hz.2))
  obtain ⟨z',hz',hz'0⟩ := intermediate_value_Ioo' huv.le hc' ⟨hneg,hpos⟩
  have hle := hmin (show z' ∈ T from ⟨⟨hz'.1.le,(hz'.2.trans hvz).le.trans hz.2⟩,hz'0⟩)
  exact (hz'.2.trans hvz).not_ge hle

/-- The hypotheses for the *normalized* actual displacement A.
A positive multiplier on its derivative is allowed at each zero. -/
structure Close (w : Window) (B A : ℝ → ℝ) : Prop where
  continuous : ContinuousOn A (Icc w.left w.right)
  left : |A w.left - B w.left| ≤ w.tol
  right : |A w.right - B w.right| ≤ w.tol
  slope : ∀ x ∈ Ioo w.left w.right, A x = 0 →
    ∃ k : ℝ, 0 < k ∧ |k*deriv A x - deriv B x| ≤ w.tol

/-- There is exactly one zero in the closed window. It is interior
and its slope has the stated sign. -/
structure Simple (w : Window) (A : ℝ → ℝ) (x : ℝ) : Prop where
  inside : x ∈ Ioo w.left w.right
  zero : A x = 0
  slope : 0 < w.dir * deriv A x
  unique : ∀ y ∈ Icc w.left w.right, A y = 0 → y = x

variable {w : Window} {A B : ℝ → ℝ} {x : ℝ}

theorem Simple.nonzero (h : Simple w A x) : deriv A x ≠ 0 :=
  right_ne_zero_of_mul h.slope.ne'

theorem Simple.derivative (h : Simple w A x) : HasDerivAt A (deriv A x) x :=
  (differentiableAt_of_deriv_ne_zero h.nonzero).hasDerivAt

theorem Simple.order_one (h : Simple w A x) (ha : AnalyticAt ℝ A x) :
    analyticOrderAt A x = 1 :=
  ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h.zero h.nonzero

theorem Tests.close_self (h : Tests w B) : Close w B B := by
  refine ⟨fun x _ => (h.diff x).continuousAt.continuousWithinAt, ?_, ?_, ?_⟩
  · simpa using h.tol_pos.le
  · simpa using h.tol_pos.le
  · exact fun _ _ _ => ⟨1, by norm_num, by simpa using h.tol_pos.le⟩

private theorem signed {u v : ℝ} (h : w.tol < w.dir*v) (he : |u-v| ≤ w.tol) :
    0 < w.dir*u := by
  have hv := abs_le.mp he
  rcases w.dir_cases with k | k <;> rw [k] at h ⊢ <;>
    linarith only [hv.1,hv.2,h]

theorem Tests.transfer (h : Tests w B) (e : Close w B A) : ∃ x, Simple w A x := by
  let f := fun x => w.dir * A x
  have hd : w.dir ≠ 0 := by rcases w.dir_cases with a | a <;> rw [a] <;> norm_num
  have zf (x : ℝ) : f x = 0 ↔ A x = 0 := by simp [f,hd]
  have hc : ContinuousOn f (Icc w.left w.right) := continuousOn_const.mul e.continuous
  have hl : f w.left < 0 := by
    have h1 : w.tol < w.dir * (-B w.left) := by linarith only [h.left]
    have h2 : |(-A w.left)-(-B w.left)| ≤ w.tol := by
      rw [neg_sub_neg, abs_sub_comm]
      exact e.left
    simpa only [mul_neg,neg_pos] using signed h1 h2
  have hr : 0 < f w.right := signed h.right e.right
  have inner (x : ℝ) (hx : x ∈ Icc w.left w.right) (hz : f x = 0) :
      x ∈ Ioo w.left w.right := by
    exact ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩
  have deriv_pos (x : ℝ) (hx : x ∈ Icc w.left w.right) (hz : f x = 0) :
      0 < w.dir * deriv A x := by
    obtain ⟨k,hk,hk'⟩ := e.slope x (inner x hx hz) ((zf x).mp hz)
    have he := signed (h.slope x hx) hk'
    rw [mul_left_comm] at he
    exact pos_of_mul_pos_right he hk.le
  obtain ⟨x,hx,h₀⟩ := intermediate_value_Ioo h.width.le hc ⟨hl,hr⟩
  refine ⟨x,hx,(zf x).mp h₀,deriv_pos x (Ioo_subset_Icc_self hx) h₀,?_⟩
  intro y hy hzero
  have separate (u v : ℝ) (hu : w.left ≤ u) (hv : v ≤ w.right) (huv : u < v)
      (hu0 : f u = 0) (hv0 : f v = 0) : False := by
    have hsub := Icc_subset_Icc hu hv
    apply no_pair huv (hc.mono hsub) hu0 hv0
    intro z hz hz0
    have hs := deriv_pos z (hsub hz) hz0
    have hn : deriv A z ≠ 0 := right_ne_zero_of_mul hs.ne'
    have eqd := ((differentiableAt_of_deriv_ne_zero hn).hasDerivAt.const_mul w.dir).deriv
    change deriv f z = w.dir * deriv A z at eqd
    rwa [eqd]
  rcases lt_trichotomy y x with a | a | a
  · exact (separate y x hy.1 hx.2.le a ((zf y).mpr hzero) h₀).elim
  · exact a
  · exact (separate x y hx.1.le hy.2 a h₀ ((zf y).mpr hzero)).elim

end Quartic77.Tangency
