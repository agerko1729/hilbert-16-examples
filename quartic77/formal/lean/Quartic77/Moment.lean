import Quartic77.Concrete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Why the finite recurrence computes the moments on the ellipse -/

namespace Quartic77.Concrete
open Set MeasureTheory
noncomputable section

def quadratic (k v x : ℝ) : ℝ := k + (v - k) * x^2

def integral (k v : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, quadratic k v x ^ n

theorem integral_step (k v : ℝ) (n : ℕ) :
    integral k v (n+1) = (v^(n+1) + 2*(n+1 : ℕ)*k*integral k v n) / (2*(n+1 : ℕ)+1) := by
  let z := quadratic k v
  have hd (x : ℝ) : HasDerivAt z (2 * (v-k) * x) x := by
    apply ((((hasDerivAt_id' x).pow 2).const_mul (v-k)).const_add k).congr_deriv
    simp
    ring
  have hi (j : ℕ) : IntervalIntegrable (fun x ↦ z x ^ j) volume 0 1 :=
    ((continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).pow j).intervalIntegrable _ _
  let a : ℝ := 2*(n+1 : ℕ)
  have he (x : ℝ) (_ : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t ↦ t*z t^(n+1))
        ((a+1)*z x^(n+1) - (a*k)*z x^n) x := by
    apply ((hasDerivAt_id' x).mul ((hd x).pow (n+1))).congr_deriv
    simp only [Nat.add_sub_cancel, one_mul, pow_succ]
    dsimp [a, z, quadratic]
    ring
  have h₁ := (hi (n+1)).const_mul (a+1)
  have h₂ := (hi n).const_mul (a*k)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he (h₁.sub h₂)
  have hz : z 1 = v := by unfold z quadratic; ring
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, one_mul, zero_mul, sub_zero, hz] at h
  apply (eq_div_iff (by positivity)).mpr
  change integral k v (n+1) * (a+1) = v^(n+1) + a*k*integral k v n
  change (a+1)*integral k v (n+1) - a*k*integral k v n = v^(n+1) at h
  linarith only [h]

theorem moment_integral (k v : ℚ) (n : ℕ) :
    (moment k v n : ℝ) = integral k v n := by
  induction n with
  | zero => simp [moment, integral]
  | succ n ih =>
    rw [integral_step, moment]
    push_cast
    rw [ih]

end
end Quartic77.Concrete
