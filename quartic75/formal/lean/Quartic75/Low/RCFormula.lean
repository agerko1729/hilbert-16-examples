import Quartic75.Low.RCFormulaRow

/-! # The endpoint contributions on the zero ellipse -/
namespace EllipseRef
open Quartic75 Set
open Dyadic.ChordForm (wallU wallW H₁ H₂ delta)
noncomputable section
set_option autoImplicit false

theorem zu_eq : zu = quad A (-delta/(Data.q:ℝ)) := by
  funext u
  unfold zu quad
  ring

theorem zw_eq : zw = quad L (delta/(Data.p:ℝ)) := by
  funext w
  unfold zw quad
  ring

theorem zu_pos (i : Bool) {u : ℝ} (hu : u ∈ uIcc 0 (wallU (epX i))) : 0 < zu u := by
  have he : 0 < zu (wallU (epX i)) := (epX_Q_pos i).trans_eq (epX_Q i).1
  rw [zu_eq] at he ⊢
  exact quad_pos A_pos he hu

variable (i : Bool)
local notation "x₀" => epX i
local notation "R" => rho i
local notation "U₀" => wallU x₀
local notation "W₀" => wallW x₀

private theorem rowU :
    U₀*(Data.a3*moment 1 R + A*(Data.a4+Data.a5*A)*moment2 1 R) =
      A*(prim zu Data.a3 Data.a4 Data.a5 U₀ - (∫ t in (0:ℝ)..U₀, kernel zu H₂ t)) := by
  have hz : 0 < zu U₀ := (epX_Q_pos i).trans_eq (epX_Q i).1
  rw [zu_eq] at hz
  have he := row Data.a3 Data.a4 Data.a5 A_pos hz
  rw [← zu_eq, ← (epX_Q i).1, div_self A_pos.ne'] at he
  exact he

private theorem rowW :
    W₀*(Data.a0*moment (L/A) R + A*(Data.a1+Data.a2*L)*moment2 (L/A) R) =
      A*(prim zw Data.a0 Data.a1 Data.a2 W₀ - (∫ t in (0:ℝ)..W₀, kernel zw H₁ t)) := by
  have hz := zw_pos W₀
  rw [zw_eq] at hz
  have he := row Data.a0 Data.a1 Data.a2 L_pos hz
  rw [← zw_eq, ← (epX_Q i).2] at he
  exact he

private theorem correction :
    A*(prim zu Data.a3 Data.a4 Data.a5 U₀ - prim zw Data.a0 Data.a1 Data.a2 W₀) +
      R^(Chart.m-1:ℝ) * Aux.T x₀ / Chart.m = -A*eu x₀ := by
  have hq := (epX_Q_pos i).ne'
  have ha := A_pos.ne'
  have hm := Chart.m_pos.ne'
  have hp := rpow_pred (rho_pos i) Chart.m
  unfold rho at hp
  unfold prim eu LateChord.B Dyadic.ChordForm.E rho
  rw [← (epX_Q i).1, ← (epX_Q i).2, hp]
  simp only [Aux.A1, Aux.A2, LateChord.Q]
  field_simp
  ring

/-- Each moment expression equals the weighted axis contribution
plus the endpoint correction in the reduced wall primitive. -/
theorem ep_eq : ep i = A*(-eu x₀ - (∫ u in (0:ℝ)..U₀, kernel zu H₂ u) +
    (∫ w in (0:ℝ)..W₀, kernel zw H₁ w)) := by
  dsimp only [ep]
  rw [rowU, rowW]
  linarith only [correction i]

/-- The equivalent formula using the unnormalized powers of Q. -/
theorem ep_eq_raw : ep i = A*(-eu x₀ - (1/A)^Chart.m * (∫ u in (0:ℝ)..U₀, raw zu H₂ u) +
    (1/A)^Chart.m * (∫ w in (0:ℝ)..W₀, raw zw H₁ w)) := by
  rw [ep_eq, kernel_integral _ _ _ (fun _ ht => zu_pos i ht),
    kernel_integral _ _ _ (fun t _ => zw_pos t)]

#print axioms ep_eq
#print axioms ep_eq_raw

end
end EllipseRef
