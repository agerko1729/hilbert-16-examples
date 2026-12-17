import Quartic75.Tangency.DYForm

/-! # The actual one-form and the limiting cut form -/

namespace Cap75
open Quartic75
noncomputable section

/-- Algebraic equivalence of the original and reduced equations. -/
theorem alpha_eq (x y dx dy : ℝ)
    (hz : Chart.Q x y ≠ 0) (hk : Chart.Kstar x y ≠ 0) (ht : Aux.thetaDen x y ≠ 0) :
    Aux.alpha x y dx dy = Aux.thetaDen x y *
      (Aux.dfstar x y dx dy + (Data.eps:ℝ)*(dy/Aux.L y) - Aux.sigma*Aux.theta x y dx dy) := by
  have h₁ : Chart.Q x y * Chart.Kstar x y * Aux.dfstar x y dx dy =
      Chart.Kstar x y * Aux.dQ (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy) +
      (Data.nu:ℝ)*Chart.Q x y *
        Aux.dKstar (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy) := by
    unfold Chart.Q Chart.Kstar Aux.dfstar at *
    field_simp
  have h₂ : Aux.thetaDen x y * Aux.theta x y dx dy =
      Aux.omegaStar (Aux.U x y) (Aux.W x y) (Aux.U dx dy) (Aux.W dx dy) +
        (Data.eps:ℝ) * Aux.b x * dx - Aux.T x * Aux.dfstar x y dx dy := by
    rw [Aux.theta, mul_div_cancel₀ _ ht]
  dsimp only [Chart.Q,Chart.Kstar,Aux.alpha,Aux.thetaDen] at h₁ h₂ ⊢
  linear_combination -h₁ + Aux.sigma * h₂

theorem theta_linear (x y i j k l c d : ℝ) :
    Aux.theta x y (c*i+d*k) (c*j+d*l) =
      c * Aux.theta x y i j + d * Aux.theta x y k l := by
  unfold Aux.theta Aux.dfstar
  generalize Aux.U x y = u, Aux.W x y = w
  simp only [Aux.U,Aux.W,Aux.omegaStar,Aux.omega,Aux.correction,Aux.dQ,
    Aux.dKstar,Aux.dK,Aux.shift]
  ring

theorem psi_linear (x u w i j k l c d : ℝ) :
    Dyadic.ChordForm.psi x u w (c*i+d*k) (c*j+d*l) =
      c * Dyadic.ChordForm.psi x u w i j + d * Dyadic.ChordForm.psi x u w k l := by
  unfold Dyadic.ChordForm.psi Dyadic.ChordForm.df Aux.omega Aux.dQ Aux.dK
  ring

#print axioms alpha_eq
#print axioms theta_linear
#print axioms psi_linear

end
end Cap75
