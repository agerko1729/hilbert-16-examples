import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation

/-! The lower bound stated using only Mathlib definitions. -/
namespace Quartic77
open Set
noncomputable section

def evaluatePair (p q : MvPolynomial (Fin 2) ℚ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval₂ (Rat.castHom ℝ) ![z.1,z.2] p,
   MvPolynomial.eval₂ (Rat.castHom ℝ) ![z.1,z.2] q)

def PeriodicSolution (p q : MvPolynomial (Fin 2) ℚ) (z : ℝ → ℝ × ℝ) : Prop :=
  (∀ t, HasDerivAt z (evaluatePair p q (z t)) t) ∧
  (∃ s t, z s ≠ z t) ∧
  (∃ T : ℝ, 0 < T ∧ ∀ t, z (t + T) = z t)

/-- A single rational field of degree four has at least `n` limit cycles.
An open neighborhood of each orbit image meets no other periodic orbit image. -/
def HasQuarticWithCycles (n : ℕ) : Prop :=
  ∃ p q : MvPolynomial (Fin 2) ℚ, p.totalDegree = 4 ∧ q.totalDegree = 4 ∧
  ∃ z : Fin n → ℝ → ℝ × ℝ,
    (∀ i, PeriodicSolution p q (z i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (z i)) (range (z j))) ∧
    ∀ i, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range (z i) ⊆ U ∧
      ∀ u, PeriodicSolution p q u → (range u ∩ U).Nonempty → range u = range (z i)

end
end Quartic77
