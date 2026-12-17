import Quartic75.Tangency.DYRealJet
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Odd coefficients of a bounded holomorphic extension

The real function here is the odd continuation of the chord integral.
It need only agree with the test in the paper for positive arguments.
We extract its own Taylor coefficients in the convention of DYRealJet.
-/

namespace Quartic75.ComplexSeries
noncomputable section
open Filter Metric Set PowerSeries RealJet
open scoped Topology
set_option autoImplicit false

variable {f : ℂ → ℂ} {G : ℝ → ℝ} {B : ℝ}

local notation "R" => (3/20000 : ℝ)
local notation "r" => (14/100000 : ℝ)
local notation "ρ" => (1/10000 : ℝ)

private def cplx (f : ℂ → ℂ) (k : ℕ) := iteratedDeriv k f 0 / (k.factorial:ℂ)

private lemma cauchy (hf : DifferentiableOn ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ 10^9) (k : ℕ) (hk : 27 ≤ k) :
    |(cplx f k).re| ≤ (16000:ℝ)^k := by
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 R := closedBall_subset_ball (by norm_num)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (show 0 < r by norm_num) (hf.diffContOnCl_ball hsub)
    (fun z hz => hb z (hsub (sphere_subset_closedBall hz)))
  have hfac : 0 < (k.factorial:ℝ) := by positivity
  calc
    _ ≤ ‖cplx f k‖ := Complex.abs_re_le_norm _
    _ ≤ 10^9 / r^k := by
      rw [cplx, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
      rw [mul_comm, ← mul_div_assoc]
      exact h
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < r^k), ← mul_pow]
      exact (show (10:ℝ)^9 ≤ (16000*r)^27 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) hk)

private lemma real_sum (hf : DifferentiableOn ℂ f (ball 0 R))
    (hG : ∀ v : ℝ, |v| < ρ → (f (v:ℂ)).re = G v) (v : ℝ) (hv : |v| < ρ) :
    HasSum (fun k => (cplx f k).re * v^k) (G v) := by
  have hz : (v:ℂ) ∈ ball 0 R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hv.trans (by norm_num)
  have h : HasSum (fun k => cplx f k * (↑(v^k):ℂ)) (f v) := by
    apply (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun
    intro k
    simp only [cplx, Complex.ofReal_pow, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  simpa only [hG v hv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using Complex.hasSum_re h

private lemma near_origin : ∀ᶠ v : ℝ in 𝓝 0, |v| < ρ :=
  continuous_abs.continuousAt.eventually_lt_const (by norm_num)

/-- Project the complex Taylor expansion and identify the real jet. -/
theorem projected (hf : DifferentiableOn ℂ f (ball 0 R))
    (hG : ∀ v : ℝ, |v| < ρ → (f (v:ℂ)).re = G v) :
    AnalyticAt ℝ G 0 ∧ ∀ k, coeff k (jet G) = (iteratedDeriv k f 0 / (k.factorial:ℂ)).re := by
  have hp := jet_of_sum (near_origin.mono (real_sum hf hG))
  exact ⟨hp.1, fun k => by rw [hp.2, coeff_mk]; rfl⟩

theorem even_zero (ho : ∀ v : ℝ, |v| < ρ → G (-v) = -G v) (n : ℕ) :
    coeff (2*n) (jet G) = 0 := by
  have hg : (fun v => G (-v)) =ᶠ[𝓝 0] (fun v => -G v) := near_origin.mono ho
  have h := hg.iteratedDeriv_eq (2*n)
  rw [iteratedDeriv_comp_neg, neg_zero, iteratedDeriv_fun_neg, pow_mul] at h
  norm_num at h
  rw [coeff_jet, show iteratedDeriv (2*n) G 0 = 0 by linarith, zero_div]

/-- A right-hand cubic bound suffices to kill the linear term. -/
theorem one_zero (ha : AnalyticAt ℝ G 0) (h₀ : G 0 = 0)
    (h₃ : ∀ᶠ v in 𝓝[>] (0:ℝ), |G v| ≤ B * |v|^3) :
    coeff 1 (jet G) = 0 := by
  have ht := ha.differentiableAt.hasDerivAt.tendsto_slope_zero_right.abs
  simp only [zero_add, h₀, sub_zero, smul_eq_mul] at ht
  have ht' : Tendsto (fun v : ℝ => B * v^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ => B * v^2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : |deriv G 0| ≤ 0 := le_of_tendsto_of_tendsto ht ht' (by
    filter_upwards [self_mem_nhdsWithin, h₃] with v hv h
    have hp : 0 < v := hv
    rw [abs_of_pos hp] at h
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
    convert h using 1
    ring)
  simp only [coeff_jet, iteratedDeriv_one, abs_nonpos_iff.mp he, zero_div]

/-- The Cauchy estimate on radius 14/100000 absorbs the bound 10^9
from degree 27 onwards. The retained coefficients are the derivatives
of the real odd germ itself. -/
theorem odd_jet (hf : DifferentiableOn ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ 10^9)
    (hG : ∀ v : ℝ, |v| < ρ → (f (v:ℂ)).re = G v)
    (ho : ∀ v : ℝ, |v| < ρ → G (-v) = -G v)
    (h₃ : ∀ᶠ v in 𝓝[>] (0:ℝ), |G v| ≤ B * |v|^3) :
    (∀ n : ℕ, 12 ≤ n → |coeff (2*n+3) (jet G)| ≤ (16000:ℝ)^(2*n+3)) ∧
    ∀ v ∈ Ioo 0 ρ, HasSum (fun n => coeff (2*n+3) (jet G) * v^(2*n+3)) (G v) := by
  obtain ⟨ha,hc⟩ := projected hf hG
  have h₀ : G 0 = 0 := by
    have h := ho 0 (by norm_num)
    rw [neg_zero] at h
    linarith
  have h₁ := one_zero ha h₀ h₃
  constructor
  · intro n hn
    rw [hc]
    exact cauchy hf hb (2*n+3) (by omega)
  · intro v hv
    have hs : HasSum (fun k => coeff k (jet G) * v^k) (G v) := by
      simpa only [hc, cplx] using real_sum hf hG v (by rw [abs_of_pos hv.1]; exact hv.2)
    let u := fun n : ℕ => 2*n+3
    have hu : Function.Injective u := by intro i j h; unfold u at h; omega
    have hz (k : ℕ) (hk : k ∉ range u) : coeff k (jet G) * v^k = 0 := by
      by_cases h : k = 1
      · rw [h, h₁, zero_mul]
      have he : k = 2*(k/2) := by
        by_contra hn
        exact hk ⟨(k-3)/2, by unfold u; omega⟩
      rw [he, even_zero ho, zero_mul]
    exact (hu.hasSum_iff hz).mpr hs

theorem odd_coefficients (hf : DifferentiableOn ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ 10^9)
    (hG : ∀ v : ℝ, |v| < ρ → (f (v:ℂ)).re = G v)
    (ho : ∀ v : ℝ, |v| < ρ → G (-v) = -G v)
    (h₃ : ∀ᶠ v in 𝓝[>] (0:ℝ), |G v| ≤ B * |v|^3) :
    ∃ c : ℕ → ℝ, (∀ n : ℕ, 12 ≤ n → |c (2*n+3)| ≤ (16000:ℝ)^(2*n+3)) ∧
      ∀ v ∈ Ioo 0 ρ, HasSum (fun n => c (2*n+3) * v^(2*n+3)) (G v) :=
  ⟨fun k => coeff k (jet G), odd_jet hf hb hG ho h₃⟩

end
end Quartic75.ComplexSeries
