import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Polynomial moments of the short chord

The weight multiplies the Taylor coefficient with indices `k,j`.
We prove the scaled formula directly by expanding one factor
`v^2 - r^2`. Interval integrals are oriented, so all real `v`
are allowed. Passing from analytic functions to their Taylor
coefficients is a separate question.
-/

namespace ChordFormula.Beta

open MeasureTheory
open scoped Interval

noncomputable section

def weight (k j : ℕ) : ℝ :=
  ((2^(2*j+1) * (2*k).factorial * j.factorial * (k+j).factorial : ℕ) : ℝ) /
  ((k.factorial * (2*k+2*j+1).factorial : ℕ) : ℝ)

theorem weight_zero (k : ℕ) : weight k 0 = 2 / (2*(k : ℝ)+1) := by
  simp only [weight, mul_zero, add_zero, zero_add, pow_one, Nat.factorial_zero, mul_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp

theorem weight_succ (k j : ℕ) :
    weight k (j+1) = weight k j - weight (k+1) j := by
  unfold weight
  rw [show 2*k+2*(j+1)+1 = (2*k+2*j+1)+1+1 by omega,
      show 2*(k+1)+2*j+1 = (2*k+2*j+1)+1+1 by omega,
      show 2*(j+1)+1 = (2*j+1)+1+1 by omega,
      show 2*(k+1) = 2*k+1+1 by omega,
      show k+(j+1) = (k+j)+1 by omega,
      show k+1+j = (k+j)+1 by omega]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

/-- The integration-by-parts recurrence for the same factorial ratio. -/
theorem weight_recurrence (k j : ℕ) :
    weight k (j+1) = (2*((j : ℝ)+1)/(2*(k : ℝ)+1)) * weight (k+1) j := by
  unfold weight
  rw [show 2*k+2*(j+1)+1 = 2*(k+1)+2*j+1 by omega,
      show 2*(j+1)+1 = (2*j+1)+1+1 by omega,
      show 2*(k+1) = 2*k+1+1 by omega,
      show k+(j+1) = k+1+j by omega]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

def moment (v : ℝ) (n j : ℕ) : ℝ :=
  ∫ r in -v..v, r^n * (v^2-r^2)^j

theorem moment_succ (v : ℝ) (n j : ℕ) :
    moment v n (j+1) = v^2 * moment v n j - moment v (n+2) j := by
  unfold moment
  have ha : Continuous (fun r : ℝ => v^2 * (r^n * (v^2-r^2)^j)) := by fun_prop
  have hb : Continuous (fun r : ℝ => r^(n+2) * (v^2-r^2)^j) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp
  rw [pow_succ, pow_add]
  ring

theorem integral_even_scaled (v : ℝ) (k j : ℕ) :
    (∫ r in -v..v, r^(2*k) * (v^2-r^2)^j) = weight k j * v^(2*k+2*j+1) := by
  change moment v (2*k) j = _
  induction j generalizing k with
  | zero =>
    simp only [moment, pow_zero, mul_one, integral_pow, weight_zero, mul_zero, add_zero]
    simp only [Nat.cast_mul, Nat.cast_ofNat, pow_succ, pow_mul]
    ring
  | succ j ih =>
    rw [moment_succ, show 2*k+2 = 2*(k+1) by omega, ih, ih, weight_succ,
        show 2*(k+1)+2*j+1 = (2*k+2*j+1)+2 by omega,
        show 2*k+2*(j+1)+1 = (2*k+2*j+1)+2 by omega, pow_add]
    ring

theorem integral_even (k j : ℕ) :
    (∫ s in (-1 : ℝ)..1, s^(2*k)*(1-s^2)^j) = weight k j := by
  simpa only [one_pow, mul_one] using integral_even_scaled 1 k j

theorem integral_recurrence (k j : ℕ) :
    (∫ s in (-1 : ℝ)..1, s^(2*k)*(1-s^2)^(j+1)) =
      (2*((j : ℝ)+1)/(2*(k : ℝ)+1)) *
      (∫ s in (-1 : ℝ)..1, s^(2*(k+1))*(1-s^2)^j) := by
  rw [integral_even, integral_even, weight_recurrence]

theorem integral_odd_scaled (v : ℝ) (k j : ℕ) :
    (∫ r in -v..v, r^(2*k+1) * (v^2-r^2)^j) = 0 := by
  change moment v (2*k+1) j = 0
  induction j generalizing k with
  | zero =>
    simp only [moment, pow_zero, mul_one, integral_pow,
      show 2*k+1+1 = 2*(k+1) by omega, pow_mul, neg_sq, sub_self, zero_div]
  | succ j ih =>
    rw [moment_succ, show 2*k+1+2 = 2*(k+1)+1 by omega, ih, ih, mul_zero, sub_zero]

theorem integral_odd (k j : ℕ) :
    (∫ s in (-1 : ℝ)..1, s^(2*k+1)*(1-s^2)^j) = 0 := by
  simpa only [one_pow] using integral_odd_scaled 1 k j

/-- Integrate the terms with `k+j=n` and `j≥1`. Their common power of
`v` factors out, leaving the finite sum in the coefficient formula. -/
theorem integral_diagonal (v : ℝ) (n : ℕ) (b : ℕ → ℕ → ℝ) :
    (∫ r in -v..v, ∑ k ∈ Finset.range n,
        b k (n-k) * (r^(2*k) * (v^2-r^2)^(n-k))) =
      (∑ k ∈ Finset.range n, weight k (n-k) * b k (n-k)) * v^(2*n+1) := by
  have h (k : ℕ) : Continuous
      (fun r : ℝ => b k (n-k) * (r^(2*k) * (v^2-r^2)^(n-k))) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => (h k).intervalIntegrable _ _),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [intervalIntegral.integral_const_mul, integral_even_scaled,
    show 2*k+2*(n-k)+1 = 2*n+1 by omega]
  ring


end
end ChordFormula.Beta
