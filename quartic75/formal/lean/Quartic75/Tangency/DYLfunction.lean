import Quartic75.Tangency.DYFunctions
import Quartic75.Tangency.DYWallChart
import Mathlib.RingTheory.Binomial

/-! # Analytic coefficient functions for the short chord -/

namespace ChordFormula
noncomputable section
local notation "ξ" => Dyadic.Contact.xi

/-- The coefficient function of order j in the wall offset, used for j ≥ 1. -/
def Lfunction (j : ℕ) (x : ℝ) : ℝ :=
  m.val^j / (j.factorial:ℝ) *
    (∑ l ∈ Finset.range (j+1), Ring.choose (1/2:ℝ) l * (gamma j l:ℝ) * Bfunction l x) -
    if j=1 then Ffunction x else 0

theorem Lfunction_analyticAt (j : ℕ) : AnalyticAt ℝ (Lfunction j) ξ := by
  unfold Lfunction
  apply AnalyticAt.fun_sub
  · apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum
    intro l _
    exact analyticAt_const.fun_mul (Bfunction_analytic l)
  · by_cases h : j=1
    · simpa only [if_pos h] using Ffunction_analytic
    · simp only [if_neg h]
      exact analyticAt_const

/-- The same coefficient in the signed square-root coordinate, with
the Jacobian of the inverse change of coordinates. -/
def chordFunction (j : ℕ) (r : ℝ) : ℝ :=
  Lfunction j (ξ+RealWall.inverse r) * _root_.deriv RealWall.inverse r

theorem chordFunction_analyticAt (j : ℕ) : AnalyticAt ℝ (chordFunction j) 0 := by
  let g : ℝ → ℝ := fun r => ξ+RealWall.inverse r
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.fun_add RealWall.inverse_analytic
  have h : AnalyticAt ℝ (Lfunction j) (g 0) := by
    change AnalyticAt ℝ _ (ξ+RealWall.inverse 0)
    rw [RealWall.inverse_zero, add_zero]
    exact Lfunction_analyticAt j
  exact (h.comp hg).fun_mul RealWall.inverse_analytic.deriv


end
end ChordFormula
