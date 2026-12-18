import Quartic77.Level
import Quartic77.Model.Brackets

/-!
# From the checked tangency polynomials to a return bracket

For either clipped chart the multiplier measurement can use the log
and for the whole oval it can use the derivative minus one. In both
cases the comparison is with the derivative in the probe coordinate.
The product of displacement signs is unaffected by the orientation.
-/

namespace Quartic77.Tangency.Tests

open Set Quartic77.Return

noncomputable section

variable {w : Tangency.Window} {B E P : ℝ → ℝ}

def bracket (a : Tests w B) : Return.Window := ⟨w.left, w.right, a.width⟩

theorem crossing (a : Tests w B) (hne : E w.left ≠ E w.right)
    {measure : ℝ → ℝ → ℝ} {c : ℝ} (hn : c ≠ 0)
    (hc : ContinuousOn E (Icc w.left w.right))
    (hp : ContinuousOn P (a.bracket.levels E hne).closed)
    (hv : ∀ x ∈ Icc w.left w.right, |displacement E P x / c - B x| ≤ w.tol)
    (hz : ∀ x ∈ Ioo w.left w.right, measure x 1 = 0)
    (hd : ∀ x ∈ Ioo w.left w.right, P (E x) = E x →
      ∃ d, HasStrictDerivAt P d (E x) ∧ 0 < d ∧ |measure x d - deriv B x| ≤ w.tol) :
    Crossing (a.bracket.levels E hne) P := by
  apply crossing_levels (w := a.bracket) hne hc hp hn a.opposite a.left_abs a.right_abs hv hz _ hd
  intro x hx _
  exact a.slope_abs ⟨hx.1.le,hx.2.le⟩

def levels (a : Tests w B) (hw : 0 ≤ w.left) (T : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Return.Window := a.bracket.levels (quadratic T k) (quadratic_ne T hk hw)

/-- The analytic input is in probe units. The return P itself and the
first-hit bands live in the physical section label F. -/
theorem quadratic_crossing (a : Tests w B) (hw : 0 ≤ w.left)
    (T : ℝ) {k : ℝ} (hk : k ≠ 0) {measure : ℝ → ℝ → ℝ} {c : ℝ} (hn : c ≠ 0)
    (hc : ContinuousOn P (a.levels hw T hk).closed)
    (hv : ∀ x ∈ Icc w.left w.right,
      |displacement (quadratic T k) P x / c - B x| ≤ w.tol)
    (hz : ∀ x ∈ Ioo w.left w.right, measure x 1 = 0)
    (hd : ∀ x ∈ Ioo w.left w.right, P (quadratic T k x) = quadratic T k x →
      ∃ d, HasStrictDerivAt P d (quadratic T k x) ∧ 0 < d ∧
        |measure x d - deriv B x| ≤ w.tol) :
    Crossing (a.levels hw T hk) P :=
  a.crossing (quadratic_ne T hk (w := a.bracket) hw) hn
    (quadratic_continuous T k).continuousOn hc hv hz hd

theorem quadratic_disjoint {u : Tangency.Window} {A : ℝ → ℝ}
    (a : Tests w B) (b : Tests u A) (hw : 0 ≤ w.left) (hu : 0 ≤ u.left)
    (T : ℝ) {k : ℝ} (hk : k ≠ 0) (h : w.right ≤ u.left) :
    Disjoint (a.levels hw T hk).inside (b.levels hu T hk).inside := by
  apply quadratic_apart (u := a.bracket) (w := b.bracket) T hk hw hu
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (hx.2.trans_le h).asymm hy.1

end
end Quartic77.Tangency.Tests
