import Quartic77.Statement

/-! An exact count for a specified pair of polynomials, using only Mathlib. -/
namespace Quartic77
open Set

/-- There are `n` pairwise disjoint, isolated, nonconstant periodic images.
Every nonconstant periodic solution has exactly one of those images. -/
def ExactlyCycles (p q : MvPolynomial (Fin 2) ℚ) (n : ℕ) : Prop :=
  p.totalDegree = 4 ∧ q.totalDegree = 4 ∧
  ∃ z : Fin n → ℝ → ℝ × ℝ,
    (∀ i, PeriodicSolution p q (z i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (z i)) (range (z j))) ∧
    (∀ i, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range (z i) ⊆ U ∧
      ∀ u, PeriodicSolution p q u → (range u ∩ U).Nonempty → range u = range (z i)) ∧
    (∀ u, PeriodicSolution p q u → ∃! i, range u = range (z i))

end Quartic77
