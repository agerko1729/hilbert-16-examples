import Quartic77.Return

/-!
# Brackets in two coordinates

The section can be labelled by a decreasing as well as an increasing
function of a probe coordinate. The slope estimate in probe units is
used only at fixed points, where it suffices to rule out multiplier one.
-/

namespace Quartic77.Return

open Set

noncomputable section
namespace Window

variable {w u : Window} {E : ℝ → ℝ}

/-- Sort the two levels. The value of the return in the energy label
need not lie in the probe chart. -/
def levels (w : Window) (E : ℝ → ℝ) (h : E w.left ≠ E w.right) : Window :=
  if hp : E w.left < E w.right then ⟨E w.left, E w.right, hp⟩
  else ⟨E w.right, E w.left, lt_of_le_of_ne (le_of_not_gt hp) h.symm⟩

theorem levels_product (h : E w.left ≠ E w.right) (f : ℝ → ℝ) :
    f (w.levels E h).left * f (w.levels E h).right = f (E w.left) * f (E w.right) := by
  unfold levels
  split
  · rfl
  · exact mul_comm _ _

theorem levels_inside (h : E w.left ≠ E w.right) (hc : ContinuousOn E w.closed) :
    (w.levels E h).inside ⊆ E '' w.inside := by
  unfold levels
  split
  · exact intermediate_value_Ioo w.ordered.le hc
  · exact intermediate_value_Ioo' w.ordered.le hc

theorem levels_closed (h : E w.left ≠ E w.right) (hc : ContinuousOn E w.closed) :
    (w.levels E h).closed ⊆ E '' w.closed := by
  unfold levels
  split
  · exact intermediate_value_Icc w.ordered.le hc
  · exact intermediate_value_Icc' w.ordered.le hc

theorem levels_apart (hw : E w.left ≠ E w.right) (hu : E u.left ≠ E u.right)
    (cw : ContinuousOn E w.closed) (cu : ContinuousOn E u.closed)
    (hi : InjOn E (w.inside ∪ u.inside)) (hd : Disjoint w.inside u.inside) :
    Disjoint (w.levels E hw).inside (u.levels E hu).inside := by
  apply Set.disjoint_left.mpr
  intro F hF hF'
  obtain ⟨x,hx,ex⟩ := levels_inside hw cw hF
  obtain ⟨y,hy,ey⟩ := levels_inside hu cu hF'
  have he := hi (Or.inl hx) (Or.inr hy) (ex.trans ey.symm)
  exact Set.disjoint_left.mp hd hx (he.symm ▸ hy)

end Window

/-- Displacement pulled back to the probe coordinate. A return outside
the probe interval is allowed. -/
def displacement (E P : ℝ → ℝ) (x : ℝ) : ℝ := P (E x) - E x

theorem crossing_levels {E P B slope : ℝ → ℝ} {measure : ℝ → ℝ → ℝ}
    {w : Window} {tol c : ℝ} (hne : E w.left ≠ E w.right)
    (hc : ContinuousOn E w.closed) (hp : ContinuousOn P (w.levels E hne).closed)
    (hn : c ≠ 0) (hs : B w.left * B w.right < 0)
    (hl : tol < |B w.left|) (hr : tol < |B w.right|)
    (hv : ∀ x ∈ w.closed, |displacement E P x / c - B x| ≤ tol)
    (hz : ∀ x ∈ w.inside, measure x 1 = 0)
    (hm : ∀ x ∈ w.inside, |B x| ≤ tol → tol < |slope x|)
    (hd : ∀ x ∈ w.inside, P (E x) = E x →
      ∃ d, HasStrictDerivAt P d (E x) ∧ 0 < d ∧ |measure x d - slope x| ≤ tol) :
    Crossing (w.levels E hne) P := by
  let A := fun x ↦ displacement E P x + x
  have va : Values w A B c tol := by
    refine ⟨hn, hs, hl, hr, ?_⟩
    intro x hx
    simpa only [A,add_sub_cancel_right] using hv x hx
  refine ⟨hp, ?_, ?_⟩
  · have ht := va.displacement_signs
    have he := Window.levels_product hne (fun F ↦ P F - F)
    exact he.trans_lt (by simpa only [A,add_sub_cancel_right,displacement] using ht)
  · intro F hF hf
    obtain ⟨x,hx,rfl⟩ := Window.levels_inside hne hc hF
    obtain ⟨d,hs,hpos,he⟩ := hd x hx hf
    refine ⟨d,hs,hpos,?_⟩
    have ha : A x = x := by simp only [A,displacement,hf,sub_self,zero_add]
    intro hh
    rw [hh,hz x hx,zero_sub,abs_neg] at he
    exact (hm x hx (va.at_fixed hx ha)).not_ge he

/-- The three tangency families use k = −λ², −λ and λ². -/
def quadratic (T k x : ℝ) : ℝ := T + k*x^2

theorem quadratic_continuous (T k : ℝ) : Continuous (quadratic T k) :=
  continuous_const.add (continuous_const.mul (continuous_id.pow 2))

theorem quadratic_inj (T : ℝ) {k : ℝ} (hk : k ≠ 0) :
    InjOn (quadratic T k) (Ici 0) := by
  intro x hx y hy he
  have ht : k*x^2 = k*y^2 := add_left_cancel he
  have hh := mul_left_cancel₀ hk ht
  have hp := congrArg Real.sqrt hh
  simpa only [Real.sqrt_sq hx, Real.sqrt_sq hy] using hp

theorem quadratic_ne (T : ℝ) {k : ℝ} (hk : k ≠ 0) {w : Window} (hw : 0 ≤ w.left) :
    quadratic T k w.left ≠ quadratic T k w.right := by
  intro he
  exact w.ordered.ne (quadratic_inj T hk hw (hw.trans w.ordered.le) he)

theorem quadratic_apart (T : ℝ) {k : ℝ} (hk : k ≠ 0) {u w : Window}
    (hu : 0 ≤ u.left) (hw : 0 ≤ w.left) (h : Disjoint u.inside w.inside) :
    Disjoint (u.levels (quadratic T k) (quadratic_ne T hk hu)).inside
      (w.levels (quadratic T k) (quadratic_ne T hk hw)).inside := by
  apply Window.levels_apart _ _ (quadratic_continuous T k).continuousOn
    (quadratic_continuous T k).continuousOn _ h
  apply (quadratic_inj T hk).mono
  rintro x (hx | hx)
  · exact hu.trans hx.1.le
  · exact hw.trans hx.1.le

end
end Quartic77.Return
