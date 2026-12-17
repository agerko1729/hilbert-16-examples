import Quartic75.Tangency.DYChange
import Quartic75.Tangency.DYUnique
import Quartic75.Tangency.DYLocalMoment
import Quartic75.Tangency.DYApprox

/-!
# From the real contour integral to the kernel-checked arithmetic

All constants in the integral and in the twelve algebraic expressions
are fixed by the quartic. The local error estimate is one-sided.
-/
namespace Quartic75.Actual
open ChordFormula Set Filter
open scoped Topology
noncomputable section
local notation "G" => Dyadic.ChordForm.chord
local notation "raw₀" => Dyadic.Result.raw

theorem error : ∃ D : ℝ, ∀ᶠ v in 𝓝[>] (0:ℝ),
    |G v - ∑ n ∈ Finset.range 12, raw₀ (2*n+3) * v^(2*n+3)| ≤ D * v^26 := by
  have hy := RealWall.inverse_analytic
  have hy₀ := RealWall.inverse_zero
  obtain ⟨D,hD⟩ := Integrate.upper_error (I := Dyadic.ChordForm.I) (H := chordFunction)
    (Integrate.continuousOn_of_analyticAt (Dyadic.Approx.I_analyticAt hy hy₀))
    (Dyadic.Approx.I_bound hy hy₀) (fun j _ _ => Dyadic.Approx.H_analyticAt hy hy₀ j)
  refine ⟨D, ?_⟩
  filter_upwards [hD, Dyadic.ChordForm.chord_change.filter_mono nhdsWithin_le_nhds] with v hv hc
  have hs : (∑ n ∈ Finset.range 12, Integrate.coeff (Integrate.jetCoeff chordFunction) n * v^(2*n+3)) =
      ∑ n ∈ Finset.range 12, raw₀ (2*n+3) * v^(2*n+3) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [integrate_raw n (Finset.mem_range.mp hn)]
  rw [hs] at hv
  rw [hc]
  exact hv

theorem cubic : ∃ B : ℝ, ∀ᶠ v in 𝓝[>] (0:ℝ), |G v| ≤ B * |v|^3 := by
  obtain ⟨D,hD⟩ := error
  let B := ∑ n ∈ Finset.range 12, |raw₀ (2*n+3)|
  refine ⟨|D| + B, ?_⟩
  filter_upwards [hD, self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with v hv hp h₁
  change 0 < v at hp
  rw [abs_of_pos hp]
  let p := ∑ n ∈ Finset.range 12, raw₀ (2*n+3) * v^(2*n+3)
  have hb : |p| ≤ B * v^3 := by
    unfold p B
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro n _
    rw [abs_mul, abs_pow, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h₁.le (by omega)) (abs_nonneg _)
  have hc : D * v^26 ≤ |D| * v^3 :=
    mul_le_mul (le_abs_self D) (pow_le_pow_of_le_one hp.le h₁.le (by omega))
      (by positivity) (abs_nonneg _)
  have ha : |G v| ≤ |G v - p| + |p| := by
    simpa only [sub_add_cancel] using abs_add_le (G v - p) p
  rw [add_mul]
  exact ha.trans (add_le_add (hv.trans hc) hb)

theorem identification (c : ℕ → ℝ)
    (hs : ∀ᶠ v in 𝓝[>] (0:ℝ), HasSum (fun n => c (2*n+3)*v^(2*n+3)) (G v)) :
    ∀ n < 12, c (2*n+3) = raw₀ (2*n+3) := by
  obtain ⟨D,hD⟩ := error
  exact Unique.coefficients (c := fun n => c (2*n+3)) (d := fun n => raw₀ (2*n+3)) hs hD

end
end Quartic75.Actual
