import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Taylor series of one-variable real analytic germs at zero

The coefficients are the iterated derivatives divided by factorials.
All identities depend only on the functions near zero. In particular,
division requires a nonzero denominator only at zero.
-/

namespace Quartic75.RealJet
noncomputable section
open Filter PowerSeries
open scoped Topology
set_option autoImplicit false

local notation "PS" => PowerSeries ℝ
local notation "D" => PowerSeries.derivative ℝ

def jet (f : ℝ → ℝ) : PS := mk (fun n => iteratedDeriv n f 0 / n.factorial)

variable {f g : ℝ → ℝ}

theorem coeff_jet (f : ℝ → ℝ) (n : ℕ) :
    coeff n (jet f) = iteratedDeriv n f 0 / n.factorial := by rw [jet, coeff_mk]

@[simp] theorem jet_zero (f : ℝ → ℝ) : constantCoeff (jet f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_jet]
  simp

theorem jet_congr (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext n
  rw [coeff_jet, coeff_jet, h.iteratedDeriv_eq n]

@[simp] theorem jet_const (x : ℝ) : jet (fun _ => x) = C x := by
  ext n
  rw [coeff_jet, iteratedDeriv_const, coeff_C]
  by_cases h : n = 0 <;> simp [h]

@[simp] theorem jet_id : jet (fun x => x) = X := by
  ext n
  rw [coeff_jet, iteratedDeriv_fun_id_zero, coeff_X]
  by_cases h : n = 1 <;> simp [h]

theorem jet_deriv (f : ℝ → ℝ) : jet (deriv f) = D (jet f) := by
  ext n
  rw [coeff_derivative, coeff_jet, coeff_jet, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem jet_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x + g x) = jet f + jet g := by
  ext n
  simp only [map_add, coeff_jet]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem jet_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x - g x) = jet f - jet g := by
  ext n
  simp only [map_sub, coeff_jet]
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem jet_neg (f : ℝ → ℝ) : jet (fun x => -f x) = -jet f := by
  ext n
  rw [map_neg, coeff_jet, coeff_jet, iteratedDeriv_fun_neg, neg_div]

theorem jet_const_mul (k : ℝ) (f : ℝ → ℝ) :
    jet (fun x => k*f x) = C k * jet f := by
  ext n
  rw [coeff_C_mul, coeff_jet, coeff_jet, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma next {A B : PS} {n : ℕ} (h : coeff n (D A) = coeff n (D B)) :
    coeff (n+1) A = coeff (n+1) B := by
  rw [coeff_derivative, coeff_derivative] at h
  exact mul_right_cancel₀ (by positivity) h

/-- Use both Leibniz rules, one order at a time. -/
theorem jet_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x * g x) = jet f * jet g := by
  ext n
  induction n generalizing f g with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n ih =>
    have hm : deriv (fun x => f x * g x) =ᶠ[𝓝 0]
        (fun x => f x * deriv g x + g x * deriv f x) := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hx hy
      rw [deriv_fun_mul hx.differentiableAt hy.differentiableAt]
      ring
    apply next
    rw [← jet_deriv, jet_congr hm, jet_add (hf.fun_mul hg.deriv) (hg.fun_mul hf.deriv),
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add, ih hf hg.deriv,
      ih hg hf.deriv, jet_deriv, jet_deriv]

theorem jet_pow (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    jet (fun x => f x ^ n) = jet f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, jet_mul (hf.fun_pow n) hf, ih]

theorem jet_inv (hf : AnalyticAt ℝ f 0) (h₀ : f 0 ≠ 0) :
    jet (fun x => (f x)⁻¹) = (jet f)⁻¹ := by
  have hm : (fun x => f x * (f x)⁻¹) =ᶠ[𝓝 0] (fun _ => 1) := by
    filter_upwards [hf.continuousAt.eventually_ne h₀] with x hx
    exact mul_inv_cancel₀ hx
  have he := jet_congr hm
  rw [jet_mul hf (hf.fun_inv h₀), jet_const, map_one] at he
  have h := PowerSeries.inv_mul_cancel (jet f) (by simpa using h₀)
  linear_combination (jet f)⁻¹ * he - jet (fun x => (f x)⁻¹) * h

theorem jet_div (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (h₀ : g 0 ≠ 0) :
    jet (fun x => f x / g x) = jet f * (jet g)⁻¹ := by
  simp only [div_eq_mul_inv, jet_mul hf (hg.fun_inv h₀), jet_inv hg h₀]

private lemma constant_subst (A B : PS) (h : constantCoeff B = 0) :
    constantCoeff (A.subst B) = constantCoeff A := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' h),
    finsum_eq_single _ 0]
  · simp
  · intro j hj
    simp [coeff_zero_eq_constantCoeff, h, hj]

/-- Both chain rules express each coefficient in terms of lower orders. -/
theorem jet_comp (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (h₀ : g 0 = 0) :
    jet (fun x => f (g x)) = (jet f).subst (jet g) := by
  have hz : constantCoeff (jet g) = 0 := (jet_zero g).trans h₀
  have hs := HasSubst.of_constantCoeff_zero' hz
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h₀] using hg.continuousAt.tendsto
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, constant_subst _ _ hz, h₀]
    | succ n =>
      have hm : deriv (fun x => f (g x)) =ᶠ[𝓝 0] (fun x => deriv f (g x) * deriv g x) := by
        filter_upwards [ht.eventually hf.eventually_analyticAt, hg.eventually_analyticAt]
          with x hx hy
        exact (hx.differentiableAt.hasDerivAt.comp x hy.differentiableAt.hasDerivAt).deriv
      have hc : AnalyticAt ℝ (fun x => deriv f (g x)) 0 := by
        have hp : AnalyticAt ℝ (deriv f) (g 0) := by rw [h₀]; exact hf.deriv
        exact hp.comp hg
      apply next
      rw [← jet_deriv, jet_congr hm, jet_mul hc hg.deriv, derivative_subst ℝ hs,
        ← jet_deriv, ← jet_deriv, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hl : p.1 < n+1 := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [ih p.1 hl hf.deriv]

/-- The ordinary exponential series at zero. -/
theorem jet_rexp : jet Real.exp = PowerSeries.exp ℝ := by
  apply exp_unique_of_derivative_eq_self
  · rw [← jet_deriv, Real.deriv_exp]
  · simp

theorem jet_exp_zero (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) :
    jet (fun x => Real.exp (f x)) = (PowerSeries.exp ℝ).subst (jet f) := by
  rw [jet_comp analyticAt_rexp hf h₀, jet_rexp]

theorem jet_exp (hf : AnalyticAt ℝ f 0) :
    jet (fun x => Real.exp (f x)) =
      C (Real.exp (f 0)) * (PowerSeries.exp ℝ).subst (jet f - C (f 0)) := by
  have he : (fun x => Real.exp (f x)) = (fun x => Real.exp (f 0) * Real.exp (f x - f 0)) := by
    funext x
    rw [← Real.exp_add, add_sub_cancel]
  have hc : AnalyticAt ℝ (fun _ : ℝ => f 0) 0 := analyticAt_const
  rw [he, jet_const_mul, jet_exp_zero (hf.fun_sub hc) (sub_self _), jet_sub hf hc, jet_const]

/-- Logarithmic differentiation works on either nonzero real branch. -/
theorem derivative_jet_log (hf : AnalyticAt ℝ f 0) (h₀ : f 0 ≠ 0) :
    D (jet (fun x => Real.log (f x))) = D (jet f) * (jet f)⁻¹ := by
  have hm : deriv (fun x => Real.log (f x)) =ᶠ[𝓝 0] (fun x => deriv f x / f x) := by
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne h₀] with x hx hn
    exact (hx.differentiableAt.hasDerivAt.log hn).deriv
  rw [← jet_deriv, jet_congr hm, jet_div hf.deriv hf h₀, jet_deriv]

private lemma derivative_log : D (PowerSeries.log ℝ) = (1 + (X : PS))⁻¹ := by
  have he : (1 + X) * D (PowerSeries.log ℝ) = 1 := by
    rw [PowerSeries.deriv_log, add_mul, one_mul]
    ext n
    cases n with
    | zero => simp
    | succ n => simp [coeff_succ_X_mul, coeff_one, pow_succ]
  have h := PowerSeries.inv_mul_cancel (1 + (X : PS)) (by simp)
  linear_combination (1 + X)⁻¹ * he - D (PowerSeries.log ℝ) * h

theorem jet_log_one_add : jet (fun x => Real.log (1+x)) = PowerSeries.log ℝ := by
  have ha : AnalyticAt ℝ (fun x : ℝ => 1+x) 0 := by fun_prop
  have h₁ : jet (fun x => 1+x) = 1 + X := by
    rw [jet_add (f := fun _ => 1) (g := fun x => x) analyticAt_const analyticAt_id, jet_const, jet_id, map_one]
  apply PowerSeries.derivative.ext
  · rw [derivative_jet_log ha (by norm_num), h₁, derivative_log, map_add]
    simp
  · simp

theorem jet_log_one (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 1) :
    jet (fun x => Real.log (f x)) = PowerSeries.logOf (jet f) := by
  have ha : AnalyticAt ℝ (fun x : ℝ => Real.log (1+x)) 0 := by
    fun_prop (disch := norm_num)
  have hb : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0 := analyticAt_const
  have h := jet_comp ha (hf.fun_sub hb) (by rw [h₀, sub_self])
  simp only [add_sub_cancel, jet_log_one_add, jet_sub hf hb, jet_const, map_one] at h
  exact h

theorem jet_log (hf : AnalyticAt ℝ f 0) (h₀ : f 0 ≠ 0) :
    jet (fun x => Real.log (f x)) =
      C (Real.log (f 0)) + PowerSeries.logOf (C (f 0)⁻¹ * jet f) := by
  have hb : AnalyticAt ℝ (fun x => (f 0)⁻¹ * f x) 0 := analyticAt_const.fun_mul hf
  have he : (f 0)⁻¹ * f 0 = 1 := inv_mul_cancel₀ h₀
  have hc : AnalyticAt ℝ (fun x => Real.log ((f 0)⁻¹ * f x)) 0 :=
    hb.log (by rw [he]; norm_num)
  have hm : (fun x => Real.log (f x)) =ᶠ[𝓝 0]
      (fun x => Real.log (f 0) + Real.log ((f 0)⁻¹ * f x)) := by
    filter_upwards [hf.continuousAt.eventually_ne h₀] with x hx
    rw [Real.log_mul (inv_ne_zero h₀) hx, Real.log_inv]
    ring
  rw [jet_congr hm, jet_add analyticAt_const hc, jet_const, jet_log_one hb he, jet_const_mul]

/-- The Taylor series converges to the germ near zero. -/
theorem jet_sum (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 0, HasSum (fun n => coeff n (jet f) * x^n) (f x) := by
  simpa only [zero_add, smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars,
    coeff_jet, mul_comm] using hasFPowerSeriesAt_iff.mp hf.hasFPowerSeriesAt

/-- Conversely, any convergent local series gives the same coefficients. -/
theorem jet_of_sum {c : ℕ → ℝ}
    (h : ∀ᶠ x in 𝓝 0, HasSum (fun n => c n * x^n) (f x)) :
    AnalyticAt ℝ f 0 ∧ jet f = mk c := by
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    simpa only [zero_add, smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using h
  refine ⟨hp.analyticAt, ?_⟩
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  ext n
  have := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) he
  simpa only [coeff_jet, coeff_mk, FormalMultilinearSeries.coeff_ofScalars] using this

theorem jet_eq_iff (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet f = jet g ↔ f =ᶠ[𝓝 0] g := by
  refine ⟨fun he => ?_, jet_congr⟩
  filter_upwards [jet_sum hf, jet_sum hg] with x hx hy
  rw [he] at hx
  exact hx.unique hy

end
end Quartic75.RealJet
