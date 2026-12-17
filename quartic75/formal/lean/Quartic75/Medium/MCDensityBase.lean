import Quartic75.Medium.MCData

/-!
# Residuals of the medium chord approximation

The polynomial parameter runs from -1 at the approximate left
endpoint to 1 at the exact right endpoint. The four residuals
are polynomial expressions in this parameter and the approximants.
-/

namespace MidChord
open Quartic75 Dyadic Set
noncomputable section
set_option autoImplicit false

def X (a0 b t : ℝ) := (a0+b)/2 + (b-a0)*t/2
def tol : ℝ := 1/10^240

def den (x : ℝ) := Chart.m * (Q x)^2 * (K x)^2

def num (x : ℝ) :=
  (Chart.m * (ChordForm.E (Q x) (ChordForm.wallU x) (ChordForm.wallW x) - Data.g*K x) - Aux.T x) *
    ((-2*x) * Chart.m*K x + 2*(Contact.b-Contact.a*x)*Q x) +
    2*x*Chart.m*K x*(ChordForm.H₁ (Q x)*ChordForm.wallW x - ChordForm.H₂ (Q x)*ChordForm.wallU x)

def residual (x kp up wp rp : ℝ) :=
  (den x * rp - num x)*kp +
    2*x*Chart.m*(K x)^2*(ChordForm.H₁ (Q x)*wp - ChordForm.H₂ (Q x)*up)

local notation "J" => Icc (-1:ℝ) 1

/-- Pointwise checks on four candidate approximations. The only
regularity needed is differentiability of the ODE approximation
and continuity of the density used in the integral. -/
structure Approx (a0 b : ℝ) (pk pu pw pr : ℝ → ℝ) : Prop where
  ha : a0 ∈ left
  hb : b ∈ right
  dk : Differentiable ℝ pk
  cr : Continuous pr
  ini : |pk 1 - K b| ≤ tol
  term : |pk (-1) - K a0| ≤ tol
  k_bound : ∀ t ∈ J, |pk t| ≤ 2
  u_bound : ∀ t ∈ J, |pu t| ≤ 2
  w_bound : ∀ t ∈ J, |pw t| ≤ 2
  r_bound : ∀ t ∈ J, |pr t| ≤ 10^12
  u_pos : ∀ t ∈ J, 0 ≤ pu t
  w_neg : ∀ t ∈ J, pw t ≤ 0
  ode : ∀ t ∈ J, |Q (X a0 b t)*deriv pk t - Chart.m*X a0 b t*(b-a0)*pk t| ≤ tol
  u_res : ∀ t ∈ J, |ChordForm.delta*(pu t)^2 - ((Data.q:ℝ)*(1-Q (X a0 b t))-1+pk t)| ≤ tol
  w_res : ∀ t ∈ J, |ChordForm.delta*(pw t)^2 - (1-(Data.p:ℝ)*(1-Q (X a0 b t))-pk t)| ≤ tol
  r_res : ∀ t ∈ J, |residual (X a0 b t) (pk t) (pu t) (pw t) (pr t)| ≤ tol

theorem tol_pos : 0 < tol := by unfold tol; positivity

theorem X_left (a0 b : ℝ) : X a0 b (-1) = a0 := by unfold X; ring

theorem X_right (a0 b : ℝ) : X a0 b 1 = b := by unfold X; ring

theorem X_mem {a0 b t : ℝ} (ha : a0 ∈ left) (hb : b ∈ right) (ht : t ∈ J) :
    X a0 b t ∈ domain := by
  have hl := sub_nonneg.mpr (left_lt ha hb).le
  unfold X
  exact ⟨by linarith only [(left_sub ha).1, mul_le_mul_of_nonneg_left ht.1 hl],
    by linarith only [(right_sub hb).2, mul_le_mul_of_nonneg_left ht.2 hl]⟩

theorem X_der (a0 b t : ℝ) : HasDerivAt (X a0 b) ((b-a0)/2) t := by
  apply ((((hasDerivAt_id' t).const_mul (b-a0)).div_const 2).const_add ((a0+b)/2)).congr_deriv
  ring

end
end MidChord
