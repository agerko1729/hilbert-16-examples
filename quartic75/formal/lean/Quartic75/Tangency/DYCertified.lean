import Quartic75.Tangency.DYActual
import Quartic75.Tangency.DYSeven
import Quartic75.Tangency.DYComplexCap
import Quartic75.Tangency.DYComplexSeries

/-!
# Seven simple zeros of the chord integral of the fixed quartic

This module has no hypotheses on paths, quadrature, analytic continuation
or Taylor coefficients. Its zeros are zeros of the limiting contour test.
-/
namespace Quartic75.Actual
open Filter Set Metric
open scoped Topology
noncomputable section
local notation "G" => Dyadic.ChordForm.chord

/-- The coefficient of degree k in the analytic continuation of the
    integral on short chords, taken from the positive side. -/
def c (k : ℕ) := PowerSeries.coeff k (RealJet.jet G)

private theorem holomorphic :
    DifferentiableOn ℂ Dyadic.ComplexCap.cap (ball 0 (3/20000)) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  exact (Dyadic.ComplexCap.analytic hz).differentiableAt.differentiableWithinAt

private theorem project (v : ℝ) (hv : |v| < 1/10000) :
    (Dyadic.ComplexCap.cap (v:ℂ)).re = G v := by
  rw [Dyadic.ComplexCap.real_eq (lt_trans hv (by norm_num)), Complex.ofReal_re]

theorem analytic : AnalyticAt ℝ G 0 := (ComplexSeries.projected holomorphic project).1

theorem power_series :
    (∀ n : ℕ, 12 ≤ n → |c (2*n+3)| ≤ (16000:ℝ)^(2*n+3)) ∧
    ∀ v ∈ Ioo 0 (1/10000:ℝ), HasSum (fun n => c (2*n+3)*v^(2*n+3)) (G v) := by
  obtain ⟨B,hB⟩ := cubic
  refine ComplexSeries.odd_jet holomorphic ?_ project (fun v _ => Dyadic.ChordForm.chord_neg v) hB
  intro z hz
  rw [mem_ball_zero_iff] at hz
  exact Dyadic.ComplexCap.bound hz

theorem first : ∀ n < 12, c (2*n+3) = Dyadic.Result.raw (2*n+3) := by
  apply identification
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1/10000 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with v hv hv'
  exact power_series.2 v ⟨hv,hv'⟩

theorem recurrence (i : Fin 12) : c (2*i.val+3) = ChordFormula.coefficient (i.val+1) :=
  (first i.val i.isLt).trans (ChordFormula.agreement i).symm

theorem expansion : Dyadic.Series.Expansion G c := by
  refine ⟨first,power_series.1,?_⟩
  intro v hv
  exact power_series.2 v ⟨hv.1, by linarith only [hv.2, Cheb.ordinary_bounds.2]⟩

theorem seven :
    ∃ w : Fin 7 → ℝ, Function.Injective w ∧ ∀ j, Dyadic.Series.ShortRoot G j (w j) :=
  expansion.seven

end
end Quartic75.Actual
