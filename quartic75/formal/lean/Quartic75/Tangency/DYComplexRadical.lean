import Quartic75.Tangency.DYForm
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Principal complex branch of the exponential radical

The argument of the square root stays in the open disk of
radius one around one. This gives joint holomorphicity,
a uniform bound, and agreement with the positive real branch.
-/

namespace Dyadic.ComplexRadical
noncomputable section

def factored (ρ h : ℂ) :=
  Complex.exp h * Complex.sqrt (1 + ρ*(Complex.exp (-h)-1))

theorem disk {ρ h : ℂ} (h1 : ‖ρ‖ * (2*‖h‖) < 1) (h2 : ‖h‖ ≤ 1) :
    ‖ρ*(Complex.exp (-h)-1)‖ < 1 := by
  rw [norm_mul]
  have he := Complex.norm_exp_sub_one_le (x := -h) (by simpa using h2)
  rw [norm_neg] at he
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg ρ)).trans_lt h1

theorem analytic {ρ h : ℂ} (h1 : ‖ρ‖ * (2*‖h‖) < 1) (h2 : ‖h‖ ≤ 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => factored p.1 p.2) (ρ,h) := by
  have hs := Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds (Complex.mem_slitPlane_of_norm_lt_one (disk h1 h2)))
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (ρ,h) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hb : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (ρ,h) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => 1+p.1*(Complex.exp (-p.2)-1)) (ρ,h) :=
    analyticAt_const.add (ha.mul (hb.neg.cexp'.sub analyticAt_const))
  exact hb.cexp'.mul (hs.comp (f := fun p : ℂ × ℂ => 1+p.1*(Complex.exp (-p.2)-1))
    (x := (ρ,h)) hg)

theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

theorem bound {ρ h : ℂ} (h1 : ‖ρ‖ * (2*‖h‖) < 1) (h2 : ‖h‖ ≤ 1) :
    ‖factored ρ h‖ ≤ 6 := by
  let z := 1+ρ*(Complex.exp (-h)-1)
  have hz : ‖z‖ ≤ 2 := by
    have e := norm_add_le (1:ℂ) (ρ*(Complex.exp (-h)-1))
    rw [norm_one] at e
    exact e.trans (by linarith only [disk h1 h2])
  have hs : ‖Complex.sqrt z‖ ≤ 2 := by
    have he : ‖Complex.sqrt z‖^2 = ‖z‖ := by rw [← norm_pow, sqrt_sq]
    nlinarith only [he, hz]
  have he : ‖Complex.exp h‖ ≤ 3 := by
    have e := norm_sub_norm_le (Complex.exp h) (1:ℂ)
    rw [norm_one] at e
    linarith only [e, h2, Complex.norm_exp_sub_one_le h2]
  change ‖Complex.exp h * Complex.sqrt z‖ ≤ 6
  rw [norm_mul]
  calc
    _ ≤ 3*2 := mul_le_mul he hs (norm_nonneg _) (by norm_num)
    _ = 6 := by norm_num

theorem real_eq {ρ h : ℝ} (h1 : ‖(ρ:ℂ)‖ * (2*‖(h:ℂ)‖) < 1) (h2 : ‖(h:ℂ)‖ ≤ 1) :
    factored ρ h = ↑(Real.exp h * Real.sqrt (1+ρ*(Real.exp (-h)-1))) := by
  let z := ρ*(Real.exp (-h)-1)
  have hcast : (z : ℂ) = (ρ:ℂ)*(Complex.exp (-(h:ℂ))-1) := by simp [z]
  have hd := disk h1 h2
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at hd
  have hz : 0 ≤ 1+z := by linarith only [(abs_lt.mp hd).1]
  have hs : Complex.sqrt ((1+z : ℝ) : ℂ) = (Real.sqrt (1+z) : ℂ) := by
    rw [Complex.sqrt_eq_real_add_ite]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz, Complex.ofReal_re,
      sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    rw [add_self_div_two]
  change factored ρ h = ↑(Real.exp h * Real.sqrt (1+z))
  rw [factored, ← hcast, ← Complex.ofReal_one, ← Complex.ofReal_add, hs,
    Complex.ofReal_mul, Complex.ofReal_exp]


end
end Dyadic.ComplexRadical
