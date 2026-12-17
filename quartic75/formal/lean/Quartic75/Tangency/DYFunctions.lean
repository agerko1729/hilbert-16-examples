import Quartic75.Tangency.DYWall
import Mathlib.Analysis.Analytic.Order

/-! # Rational functions in the offset expansion of the chord integrand -/
noncomputable section
namespace ChordFormula
open Quartic75
open Dyadic.ChordForm (H₁ H₂ delta wallU wallW)
local notation "ξ" => Dyadic.Contact.xi

def Ffunction (x : ℝ) := _root_.deriv Dyadic.ChordForm.wallF x

def Bfunction (l : ℕ) (x : ℝ) :=
  let z := Dyadic.Contact.Q x
  let k := Dyadic.Contact.K x
  let w := wallW x
  let u := wallU x
  (-2*x)/(z^2*k) * (H₁ z * w * (k / ((-delta)*w^2))^l - H₂ z * u * (k / (delta*u^2))^l)

theorem wallF_analytic : AnalyticAt ℝ Dyadic.ChordForm.wallF ξ := by
  have hd := mul_ne_zero Dyadic.Contact.xi_Q.ne' Dyadic.Contact.xi_K.ne'
  unfold Dyadic.ChordForm.wallF Dyadic.ChordForm.F Dyadic.ChordForm.E
    Aux.T Aux.A1 Aux.A2 Aux.Q Aux.K wallU wallW Aux.U Aux.W
  fun_prop (disch := assumption)

theorem Ffunction_analytic : AnalyticAt ℝ Ffunction ξ := wallF_analytic.deriv

theorem Bfunction_analytic (l : ℕ) : AnalyticAt ℝ (Bfunction l) ξ := by
  have hd := mul_ne_zero (pow_ne_zero 2 Dyadic.Contact.xi_Q.ne') Dyadic.Contact.xi_K.ne'
  have hu : 0 < wallU ξ := Uzero ▸ UWsign.1
  have hw : wallW ξ < 0 := Wzero ▸ UWsign.2
  have h1 := mul_ne_zero (neg_ne_zero.mpr Dyadic.ChordForm.delta_pos.ne') (pow_ne_zero 2 hw.ne)
  have h2 := mul_ne_zero Dyadic.ChordForm.delta_pos.ne' (pow_ne_zero 2 hu.ne')
  change AnalyticAt ℝ (fun x => Bfunction l x) ξ
  simp only [Bfunction]
  unfold H₁ H₂ Dyadic.ChordForm.H Dyadic.Contact.Q Dyadic.Contact.K
    Chart.Q Chart.K Aux.Q Aux.K wallU wallW Aux.U Aux.W
  fun_prop (disch := assumption)

end ChordFormula
