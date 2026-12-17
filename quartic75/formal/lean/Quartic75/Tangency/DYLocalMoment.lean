import Quartic75.Tangency.DYLocal
import Quartic75.Tangency.DYMoment
import Quartic75.Tangency.DYLfunction
import Quartic75.Tangency.DYIntegrate

/-!
# Taylor coefficients of the real coefficient functions

The finite weighted moments agree with the Taylor coefficients after
the analytic change of coordinates. Recovering the expansion of the
whole chord also requires a remainder estimate for its integrand.
-/

namespace ChordFormula
noncomputable section
open Quartic75.RealJet
open PowerSeries (C coeff)
local notation "ξ" => Dyadic.Contact.xi

private theorem shifted {f : ℝ → ℝ} (hf : AnalyticAt ℝ f ξ) :
    AnalyticAt ℝ (fun x => f (ξ+x)) 0 := by
  let g : ℝ → ℝ := fun x => ξ+x
  have h : AnalyticAt ℝ f (g 0) := by simpa only [g,add_zero] using hf
  exact h.comp (analyticAt_const.fun_add analyticAt_id)

private theorem jet_sum_range (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k, AnalyticAt ℝ (f k) 0) :
    jet (fun x => ∑ k ∈ Finset.range n, f k x) = ∑ k ∈ Finset.range n, jet (f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : AnalyticAt ℝ (fun x => ∑ k ∈ Finset.range n, f k x) 0 :=
      Finset.analyticAt_fun_sum _ (fun i _ => hf i)
    simp only [Finset.sum_range_succ, jet_add ha (hf n), ih]

theorem jet_L (j : ℕ) : jet (fun x => Lfunction j (ξ+x)) = wallL j := by
  let a := m.val^j / (j.factorial:ℝ)
  let b := fun l => Ring.choose (1/2:ℝ) l * (gamma j l:ℝ)
  let f := fun l x => b l * Bfunction l (ξ+x)
  let g := fun x => ∑ l ∈ Finset.range (j+1), f l x
  let h := fun x => if j=1 then Ffunction (ξ+x) else 0
  have hf (l) : AnalyticAt ℝ (f l) 0 :=
    analyticAt_const.fun_mul (shifted (Bfunction_analytic l))
  have hg : AnalyticAt ℝ g 0 := Finset.analyticAt_fun_sum _ (fun i _ => hf i)
  have hh : AnalyticAt ℝ h 0 := by
    by_cases he : j=1
    · simpa only [h,if_pos he] using shifted Ffunction_analytic
    · simp only [h,if_neg he]
      exact analyticAt_const
  have eg : jet g = ∑ l ∈ Finset.range (j+1), C (b l) * wallB l := by
    rw [show jet g = _ from jet_sum_range _ f hf]
    apply Finset.sum_congr rfl
    intro l _
    unfold f
    rw [jet_const_mul, jet_B]
  have eh : jet h = if j=1 then PowerSeries.derivative ℝ wallF else 0 := by
    by_cases he : j=1
    · simpa only [h,if_pos he] using jet_F
    · simp only [h,if_neg he,jet_const,map_zero]
  change jet (fun x => a*g x-h x) = _
  rw [jet_sub (analyticAt_const.fun_mul hg) hh, jet_const_mul, eg, eh]
  rfl

theorem jet_chordFunction (j : ℕ) : jet (chordFunction j) = chordForm j := by
  unfold chordFunction chordForm
  rw [RealWall.transformed_jet (shifted (Lfunction_analyticAt j)), jet_L]

theorem weightedMoment_jet (k j : ℕ) :
    (weightedMoment k j).val = Beta.weight k j * coeff (2*k) (jet (chordFunction j)) := by
  rw [jet_chordFunction, weightedMoment_form]

theorem coefficient_jet (n : ℕ) :
    coefficient n = ∑ k ∈ Finset.range n,
      Beta.weight k (n-k) * coeff (2*k) (jet (chordFunction (n-k))) := by
  simp only [jet_chordFunction, coefficient_form]

/-- The index in the integration theorem starts at degree three. -/
theorem integrate_coeff (n : ℕ) :
    Integrate.coeff (Integrate.jetCoeff chordFunction) n = coefficient (n+1) := by
  simp only [Integrate.coeff, Integrate.jetCoeff, coefficient_jet, coeff_jet]

/-- Numerical enclosures at all twelve odd degrees are for the real moments. -/
theorem integrate_raw (n : ℕ) (hn : n < 12) :
    Integrate.coeff (Integrate.jetCoeff chordFunction) n = Dyadic.Result.raw (2*n+3) := by
  rw [integrate_coeff]
  exact agreement ⟨n,hn⟩


end
end ChordFormula
