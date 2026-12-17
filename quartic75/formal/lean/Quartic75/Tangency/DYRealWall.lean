import Quartic75.Tangency.DYWallChart
import Quartic75.Tangency.DYRowPower
import Quartic75.Tangency.DYRealJet

/-!
# Taylor coefficients of the real wall coordinate and its inverse

The analytic and formal changes of variable agree at every order.
The real coordinate uses the positive branch of the square root.
-/
namespace ChordFormula.RealWall
noncomputable section
open Quartic75 Quartic75.RealJet PowerSeries Filter
open scoped Topology
local notation "PS" => PowerSeries ℝ
local notation "X₀" => (PowerSeries.X : PS)
local notation "diff" => PowerSeries.derivative ℝ

private lemma jet_quad (a b c : Term) :
    jet (fun y => a.val + b.val*y + c.val*y^2) = toSeries [a,b,c] := by
  have hy : AnalyticAt ℝ (fun y : ℝ => y) 0 := analyticAt_id
  rw [jet_add (by fun_prop) (by fun_prop), jet_add (by fun_prop) (by fun_prop),
    jet_const_mul, jet_const_mul, jet_const, jet_pow hy, jet_id]
  ext n
  rw [map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow,
    toSeries, coeff_mk]
  by_cases hn : n < 3
  · interval_cases n <;> simp [atD]
  · rw [atD_out (by simp; omega), Term.val_zero]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]

theorem Q_jet : jet Q = toSeries ChordFormula.Q := by
  rw [ChordFormula.Q, ← jet_quad]
  congr 1
  funext y
  rw [Q_quad, Q_zero, ← Qzero, toSeries_zero]
  change (1-d*d-x*x).val + _ + _ = _
  simp [x]

theorem K_jet : jet K = toSeries ChordFormula.K := by
  rw [ChordFormula.K, ← jet_quad]
  congr 1
  funext y
  rw [K_quad, K_zero, ← Kzero, toSeries_zero]
  change ((-(p*c*c+q*e*e)*x+2*(q-p)*c*e*d)*x+(1-(p*e*e+q*c*c)*d*d)).val + _ + _ = _
  simp only [Term.val_add, Term.val_mul, Term.val_two, Term.val_sub, Term.val_neg,
    x, Term.val_real, data_c, data_e, p, q, d, val_datum, Dyadic.Contact.a, Dyadic.Contact.b]
  ring

private lemma log_derivative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hf₀ : 0 < f 0) :
    diff (jet (fun y => Real.log (f y))) = diff (jet f) * (jet f)⁻¹ := by
  have h : _root_.deriv (fun y => Real.log (f y)) =ᶠ[𝓝 0]
      fun y => _root_.deriv f y / f y := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hf₀.ne']
      with y ha hn
    exact (ha.differentiableAt.hasDerivAt.log hn).deriv
  rw [← jet_deriv, jet_congr h, jet_div hf.deriv hf hf₀.ne', jet_deriv]

theorem height_jet : jet height = wallHeight := by
  apply PowerSeries.derivative.ext
  · have h : height = fun y => Real.log (Q y) + m.val⁻¹ * Real.log (K y) := by
      funext y
      change Real.log (Q y) + Real.log (K y) / m.val = _
      rw [div_eq_mul_inv, mul_comm]
    rw [h, jet_add ((Q_analytic 0).log Q_pos)
      (analyticAt_const.fun_mul ((K_analytic 0).log K_pos)),
      jet_const_mul, map_add, Derivation.leibniz, derivative_C,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, log_derivative (Q_analytic 0) Q_pos,
      log_derivative (K_analytic 0) K_pos, Q_jet, K_jet, wallHeight_derivative]
    rfl
  · simp [wallHeight, height_zero]

theorem beta_jet : jet beta = wallBeta := by
  have hy : AnalyticAt ℝ (fun y : ℝ => y) 0 := analyticAt_id
  have eq : jet height = C Chart.T - X₀^2 * jet beta := by
    rw [funext height_eq, jet_sub analyticAt_const ((hy.fun_pow 2).fun_mul beta_analytic),
      jet_const, jet_mul (hy.fun_pow 2) beta_analytic, jet_pow hy, jet_id]
  rw [height_jet, wallHeight] at eq
  have h : X₀^2 * jet beta = X₀^2 * wallBeta := sub_right_inj.mp eq.symm
  ext n
  simpa only [coeff_X_pow_mul] using congrArg (coeff (n+2)) h

theorem root_jet : jet root = wallRoot := by
  apply (Powers.exists_sqrt wallBeta wallBeta_pos).unique _ wallRoot_ok
  refine ⟨by simpa using root_pos 0, ?_⟩
  rw [← jet_pow root_analytic, jet_congr root_sq, beta_jet]

theorem parameter_jet : jet parameter = X₀ * wallRoot := by
  rw [show parameter = fun y => y * root y from rfl,
    jet_mul (show AnalyticAt ℝ (fun y : ℝ => y) 0 from analyticAt_id) root_analytic,
    jet_id, root_jet]

private lemma inverse_eq (f p y : PS) (hp : HasSubst p) (hy : HasSubst y)
    (hf : f.subst p = X₀) (hr : p.subst y = X₀) : f = y := by
  calc
    f = f.subst (p.subst y) := by rw [hr, X_subst]
    _ = y := by rw [← subst_comp_subst_apply hp hy f, hf, subst_X hy]

theorem inverse_jet : jet inverse = wallY := by
  have he : jet (fun x => inverse (parameter x)) = jet (fun x => x) :=
    jet_congr left_inverse
  rw [jet_comp inverse_analytic parameter_analytic parameter_zero, parameter_jet, jet_id] at he
  exact inverse_eq (jet inverse) (X₀ * wallRoot) wallY
    (HasSubst.of_constantCoeff_zero' (by simp))
    (HasSubst.of_constantCoeff_zero' wallY_ok.1) he wallY_ok.2.2

theorem transformed_jet {H : ℝ → ℝ} (hH : AnalyticAt ℝ H 0) :
    jet (fun r => H (inverse r) * _root_.deriv inverse r) =
      (jet H).subst wallY * diff wallY := by
  have h : AnalyticAt ℝ H (inverse 0) := by rw [inverse_zero]; exact hH
  have h' : AnalyticAt ℝ (fun r => H (inverse r)) 0 := h.comp inverse_analytic
  rw [jet_mul h' inverse_analytic.deriv, jet_comp hH inverse_analytic inverse_zero,
    jet_deriv, inverse_jet]

/-- The finite dot product gives the even Taylor coefficient of the
corresponding real one-form after the wall change of variable. -/
theorem dot_taylor {H : ℝ → ℝ} (hH : AnalyticAt ℝ H 0) (k : ℕ) (w : Row)
    (hw : Agrees w (jet H) (2*k+1)) :
    (dot k w).val =
      iteratedDeriv (2*k) (fun r => H (inverse r) * _root_.deriv inverse r) 0 /
        (2*k).factorial := by
  rw [dot_coeff k w (jet H) hw, ← transformed_jet hH, coeff_jet]


end
end ChordFormula.RealWall
