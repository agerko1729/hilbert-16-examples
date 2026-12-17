import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# A simple return from two endpoint signs

The displacement and its test may have different units.
The multiplier estimate is needed only at fixed points. Its limiting
slope need only be bounded away from zero on the part of the bracket
where the value test is small. The same argument works for a logarithm
of the multiplier or a scaled difference from one.
-/

namespace Quartic77.Return

open Set

noncomputable section

structure Window where
  left : ℝ
  right : ℝ
  ordered : left < right

def Window.inside (w : Window) : Set ℝ := Ioo w.left w.right
def Window.closed (w : Window) : Set ℝ := Icc w.left w.right

/-- Scalar data for a return on one bracket. This includes no assumption
that a fixed point exists. -/
structure Crossing (w : Window) (P : ℝ → ℝ) : Prop where
  continuous : ContinuousOn P w.closed
  signs : (P w.left - w.left) * (P w.right - w.right) < 0
  simple : ∀ x ∈ w.inside, P x = x →
    ∃ d : ℝ, HasStrictDerivAt P d x ∧ 0 < d ∧ d ≠ 1

variable {w : Window} {P : ℝ → ℝ}

theorem Crossing.fixed (h : Crossing w P) :
    ∃ x ∈ w.inside, P x = x ∧
      ∃ d : ℝ, HasStrictDerivAt P d x ∧ 0 < d ∧ d ≠ 1 := by
  let f := fun x ↦ P x - x
  have hc : ContinuousOn f (Icc w.left w.right) :=
    h.continuous.sub continuousOn_id
  have he : ∃ x ∈ Ioo w.left w.right, f x = 0 := by
    rcases mul_neg_iff.mp h.signs with hs | hs
    · exact intermediate_value_Ioo' w.ordered.le hc ⟨hs.2, hs.1⟩
    · exact intermediate_value_Ioo w.ordered.le hc ⟨hs.1, hs.2⟩
  obtain ⟨x, hx, he⟩ := he
  have hf := sub_eq_zero.mp he
  exact ⟨x, hx, hf, h.simple x hx hf⟩

/-- The limiting test is compared to the displacement in units of c.
The endpoints may be shared by successive brackets. -/
structure Values (w : Window) (P test : ℝ → ℝ) (c err : ℝ) : Prop where
  nonzero : c ≠ 0
  signs : test w.left * test w.right < 0
  left_margin : err < |test w.left|
  right_margin : err < |test w.right|
  approx : ∀ x ∈ w.closed, |(P x - x) / c - test x| ≤ err

variable {test : ℝ → ℝ} {c err : ℝ}

private theorem sign_transfer {a b : ℝ} (h : |a-b| < |b|) :
    (0 < b → 0 < a) ∧ (b < 0 → a < 0) := by
  constructor
  · intro hb
    rw [abs_of_pos hb] at h
    linarith only [(abs_lt.mp h).1]
  · intro hb
    rw [abs_of_neg hb] at h
    linarith only [(abs_lt.mp h).2]

theorem Values.displacement_signs (h : Values w P test c err) :
    (P w.left - w.left) * (P w.right - w.right) < 0 := by
  have hl := sign_transfer ((h.approx _ ⟨le_rfl,w.ordered.le⟩).trans_lt h.left_margin)
  have hr := sign_transfer ((h.approx _ ⟨w.ordered.le,le_rfl⟩).trans_lt h.right_margin)
  have hs : ((P w.left - w.left) / c) * ((P w.right - w.right) / c) < 0 := by
    rcases mul_neg_iff.mp h.signs with ht | ht
    · exact mul_neg_of_pos_of_neg (hl.1 ht.1) (hr.2 ht.2)
    · exact mul_neg_of_neg_of_pos (hl.2 ht.1) (hr.1 ht.2)
  rw [div_mul_div_comm] at hs
  by_contra! hn
  exact hs.not_ge (div_nonneg hn (mul_self_nonneg c))

theorem Values.at_fixed (h : Values w P test c err)
    {x : ℝ} (hx : x ∈ w.inside) (hf : P x = x) : |test x| ≤ err := by
  simpa only [hf, sub_self, zero_div, zero_sub, abs_neg] using
    h.approx x ⟨hx.1.le, hx.2.le⟩

/-- The variable x in the multiplier transformation allows a positive
change of energy scale at each level. -/
structure Slopes (w : Window) (P test slope : ℝ → ℝ) (measure : ℝ → ℝ → ℝ)
    (valueErr slopeErr : ℝ) : Prop where
  at_one : ∀ x ∈ w.inside, measure x 1 = 0
  margin : ∀ x ∈ w.inside, |test x| ≤ valueErr → slopeErr < |slope x|
  approx : ∀ x ∈ w.inside, P x = x →
    ∃ d : ℝ, HasStrictDerivAt P d x ∧ 0 < d ∧ |measure x d - slope x| ≤ slopeErr

def logMeasure (scale : ℝ → ℝ) (x d : ℝ) : ℝ := scale x * Real.log d
def diffMeasure (scale : ℝ → ℝ) (x d : ℝ) : ℝ := scale x * (d - 1)

@[simp] theorem logMeasure_one (a : ℝ → ℝ) (x : ℝ) : logMeasure a x 1 = 0 := by
  simp [logMeasure]

@[simp] theorem diffMeasure_one (a : ℝ → ℝ) (x : ℝ) : diffMeasure a x 1 = 0 := by
  simp [diffMeasure]

/-- Apply either multiplier test with a normalized displacement estimate. -/
theorem crossing_of_estimates {slope : ℝ → ℝ} {measure : ℝ → ℝ → ℝ} {eta : ℝ}
    (hc : ContinuousOn P w.closed) (hv : Values w P test c err)
    (hd : Slopes w P test slope measure err eta) : Crossing w P := by
  refine ⟨hc, hv.displacement_signs, ?_⟩
  intro x hx hf
  obtain ⟨d, hs, hp, he⟩ := hd.approx x hx hf
  refine ⟨d, hs, hp, ?_⟩
  intro hn
  rw [hn, hd.at_one x hx, zero_sub, abs_neg] at he
  exact (hd.margin x hx (hv.at_fixed hx hf)).not_ge he

end
end Quartic77.Return
