import Quartic75.Tangency.DYLfunction
import Quartic75.Tangency.DYRadical

/-!
# Uniform expansion in the height variable after changing the wall coordinate

The two ratios and the multipliers of the exponential radicals are bounded
near the contact. The error estimate includes the Jacobian of the change
of coordinates and is uniform in both variables.
-/

namespace Dyadic.Approx
open Quartic75 Asymptotics Filter
open ChordForm (H₁ H₂ delta wallU wallW)
open ChordFormula (Bfunction Ffunction Lfunction)
open ChordFormula.Radical (coeff)
open scoped Topology
noncomputable section
local notation "ξ" => Contact.xi
local notation "m" => Chart.m

def I (y : ℝ → ℝ) (r u : ℝ) := ChordForm.integrand (ξ + y r) u * deriv y r
def H (y : ℝ → ℝ) (j : ℕ) (r : ℝ) := Lfunction j (ξ + y r) * deriv y r

private def A (x : ℝ) := (-2*x)/(Contact.Q x ^2 * Contact.K x) *
  H₁ (Contact.Q x) * wallW x
private def B (x : ℝ) := (-2*x)/(Contact.Q x ^2 * Contact.K x) *
  H₂ (Contact.Q x) * wallU x
private def R (x : ℝ) := Contact.K x / ((-delta) * wallW x ^2)
private def S (x : ℝ) := Contact.K x / (delta * wallU x ^2)
private def φ (c v : ℝ) := Real.exp v * Real.sqrt (1 + c*(Real.exp (-v)-1))

private theorem analytic :
    AnalyticAt ℝ A ξ ∧ AnalyticAt ℝ B ξ ∧ AnalyticAt ℝ R ξ ∧ AnalyticAt ℝ S ξ := by
  have hd := mul_ne_zero (pow_ne_zero 2 Contact.xi_Q.ne') Contact.xi_K.ne'
  have hu : 0 < wallU ξ := ChordFormula.Uzero ▸ ChordFormula.UWsign.1
  have hw : wallW ξ < 0 := ChordFormula.Wzero ▸ ChordFormula.UWsign.2
  have h1 := mul_ne_zero (neg_ne_zero.mpr ChordForm.delta_pos.ne') (pow_ne_zero 2 hw.ne)
  have h2 := mul_ne_zero ChordForm.delta_pos.ne' (pow_ne_zero 2 hu.ne')
  unfold A B R S H₁ H₂ ChordForm.H Contact.Q Contact.K
    Chart.Q Chart.K Aux.Q Aux.K wallU wallW Aux.U Aux.W
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)

private theorem integrand_eq (x u : ℝ) :
    ChordForm.integrand x u =
      A x * (φ (R x) (m*u)-1) - B x * (φ (S x) (m*u)-1) - Ffunction x * u := by
  simp only [ChordForm.integrand, ChordForm.radical, Ffunction, A, B, R, S, φ,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem B_eq (l : ℕ) (x : ℝ) :
    Bfunction l x = A x * R x ^ l - B x * S x ^ l := by
  unfold Bfunction A B R S
  ring

local notation "O" => ((0,0) : ℝ × ℝ)

private theorem hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) O :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _

private theorem hg : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) O :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _

private theorem φ_analytic {c v : ℝ × ℝ → ℝ} (hc : AnalyticAt ℝ c O)
    (hv : AnalyticAt ℝ v O) (hv0 : v O = 0) :
    AnalyticAt ℝ (fun p => φ (c p) (v p)) O := by
  have hs : AnalyticAt ℝ (fun t : ℝ => Real.sqrt (1+t)) 0 := by
    simpa only [Real.sqrt_eq_rpow] using
      (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1/2:ℝ))).analyticAt
  have ha : AnalyticAt ℝ (fun p => c p*(Real.exp (-v p)-1)) O := by fun_prop
  have hb := hs.comp_of_eq' ha (by simp [hv0])
  exact hv.rexp.fun_mul hb

variable {y : ℝ → ℝ}

theorem H_analyticAt (hy : AnalyticAt ℝ y 0) (hy0 : y 0 = 0) (j : ℕ) :
    AnalyticAt ℝ (H y j) 0 := by
  have hx : AnalyticAt ℝ (fun r => ξ + y r) 0 := analyticAt_const.fun_add hy
  exact ((ChordFormula.Lfunction_analyticAt j).comp_of_eq' hx (by simp [hy0])).fun_mul hy.deriv

theorem I_analyticAt (hy : AnalyticAt ℝ y 0) (hy0 : y 0 = 0) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => I y p.1 p.2) O := by
  let x : ℝ × ℝ → ℝ := fun p => ξ + y p.1
  let v : ℝ × ℝ → ℝ := fun p => m * p.2
  have hx : AnalyticAt ℝ x O := analyticAt_const.fun_add (hy.comp_of_eq' hf rfl)
  have hx0 : x O = ξ := by simp [x, hy0]
  have hv : AnalyticAt ℝ v O := analyticAt_const.fun_mul hg
  have hv0 : v O = 0 := by simp [v]
  have da := analytic.1.comp_of_eq' hx hx0
  have db := analytic.2.1.comp_of_eq' hx hx0
  have df := ChordFormula.Ffunction_analytic.comp_of_eq' hx hx0
  have dr := φ_analytic (analytic.2.2.1.comp_of_eq' hx hx0) hv hv0
  have ds := φ_analytic (analytic.2.2.2.comp_of_eq' hx hx0) hv hv0
  have dy : AnalyticAt ℝ (fun p : ℝ × ℝ => deriv y p.1) O := hy.deriv.comp_of_eq' hf rfl
  simp only [I, integrand_eq]
  exact (((da.fun_mul (dr.fun_sub analyticAt_const)).fun_sub
    (db.fun_mul (ds.fun_sub analyticAt_const))).fun_sub
      (df.fun_mul hg)).fun_mul dy

private def tail (c v : ℝ) :=
  φ c v - ∑ j ∈ Finset.range 13, coeff c j * v^j

private theorem tail_eq (c v : ℝ) :
    tail c v = φ c v - 1 - ∑ j ∈ Finset.range 12, coeff c (j+1) * v^(j+1) := by
  have hc : coeff c 0 = 1 := by simp [coeff, ChordFormula.gamma]
  unfold tail
  rw [show 13 = 12+1 from rfl, Finset.sum_range_succ', hc, pow_zero]
  ring

private theorem coeff_eq (j : ℕ) (x : ℝ) :
    (∑ l ∈ Finset.range (j+1), Ring.choose (1/2:ℝ) l * (ChordFormula.gamma j l:ℝ) *
        Bfunction l x) / (j.factorial:ℝ) =
      A x * coeff (R x) j - B x * coeff (S x) j := by
  unfold coeff
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [B_eq]
  ring

private theorem L_eq (j : ℕ) (x : ℝ) :
    Lfunction j x = m^j * (A x * coeff (R x) j - B x * coeff (S x) j) -
      if j = 1 then Ffunction x else 0 := by
  rw [← coeff_eq, Lfunction, show ChordFormula.m.val = m from rfl]
  ring

private theorem sum_eq (x u : ℝ) :
    ChordForm.integrand x u - ∑ j ∈ Finset.range 12, Lfunction (j+1) x * u^(j+1) =
      A x * tail (R x) (m*u) - B x * tail (S x) (m*u) := by
  have se (j : ℕ) : Lfunction (j+1) x * u^(j+1) =
      A x * (coeff (R x) (j+1) * (m*u)^(j+1)) -
      B x * (coeff (S x) (j+1) * (m*u)^(j+1)) -
      if j = 0 then Ffunction x * u else 0 := by
    rw [L_eq, mul_pow]
    by_cases h : j = 0
    · subst j
      simp only [zero_add, ↓reduceIte, pow_one]
      ring
    · have h' : j+1 ≠ 1 := by omega
      rw [if_neg h, if_neg h']
      ring
  have su : (∑ j ∈ Finset.range 12, if j = 0 then Ffunction x * u else 0) =
      Ffunction x * u := by simp
  simp only [se, Finset.sum_sub_distrib, ← Finset.mul_sum, su, integrand_eq, tail_eq]
  ring

private theorem tail_bound {c : ℝ × ℝ → ℝ} (hc : AnalyticAt ℝ c O) :
    (fun p => tail (c p) (m*p.2)) =O[𝓝 O] (fun p : ℝ × ℝ => p.2^13) := by
  have hv : AnalyticAt ℝ (fun p : ℝ × ℝ => m*p.2) O := analyticAt_const.fun_mul hg
  have hv0 : Tendsto (fun p : ℝ × ℝ => m*p.2) (𝓝 O) (𝓝 0) := by
    simpa using hv.continuousAt.tendsto
  have h := ChordFormula.Radical.expansion (hc.continuousAt.tendsto.isBigO_one ℝ) hv0 13
  apply IsBigO.of_const_mul_right (c := m^13)
  exact h.congr_right (fun _ => mul_pow _ _ _)

private theorem scaled_tail {c a : ℝ × ℝ → ℝ}
    (ha : AnalyticAt ℝ a O) (hc : AnalyticAt ℝ c O) :
    (fun p => a p * tail (c p) (m*p.2)) =O[𝓝 O] (fun p : ℝ × ℝ => p.2^13) :=
  ((ha.continuousAt.tendsto.isBigO_one ℝ).mul (tail_bound hc)).congr_right
    (fun _ => _root_.one_mul _)

theorem I_bound (hy : AnalyticAt ℝ y 0) (hy0 : y 0 = 0) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0),
      |I y p.1 p.2 - ∑ j ∈ Finset.range 12, H y (j+1) p.1 * p.2^(j+1)| ≤ C * |p.2|^13 := by
  let x : ℝ × ℝ → ℝ := fun p => ξ + y p.1
  have hx : AnalyticAt ℝ x O := analyticAt_const.fun_add (hy.comp_of_eq' hf rfl)
  have hx0 : x O = ξ := by simp [x, hy0]
  have dy : AnalyticAt ℝ (fun p : ℝ × ℝ => deriv y p.1) O := hy.deriv.comp_of_eq' hf rfl
  have da := (analytic.1.comp_of_eq' hx hx0).fun_mul dy
  have db := (analytic.2.1.comp_of_eq' hx hx0).fun_mul dy
  have dr := analytic.2.2.1.comp_of_eq' hx hx0
  have ds := analytic.2.2.2.comp_of_eq' hx hx0
  have hb : (fun p : ℝ × ℝ =>
      I y p.1 p.2 - ∑ j ∈ Finset.range 12, H y (j+1) p.1 * p.2^(j+1)) =O[𝓝 O]
      (fun p : ℝ × ℝ => p.2^13) := by
    apply ((scaled_tail da dr).sub (scaled_tail db ds)).congr_left
    intro p
    have eq (j : ℕ) : H y (j+1) p.1 * p.2^(j+1) =
        (Lfunction (j+1) (x p) * p.2^(j+1)) * deriv y p.1 := by unfold H x; ring
    simp only [eq, ← Finset.sum_mul]
    rw [show I y p.1 p.2 = ChordForm.integrand (x p) p.2 * deriv y p.1 from rfl,
      ← sub_mul, sum_eq]
    ring
  simpa only [Real.norm_eq_abs, abs_pow] using hb.bound


end
end Dyadic.Approx
