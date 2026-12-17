import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Quotients and negative half-integer powers in the chord calculation

The series B is the square root of β. The coefficient recurrences
use terms indexed from zero as in the finite arithmetic.
-/
namespace Quartic75.Powers
noncomputable section
open PowerSeries
local notation "PS" => PowerSeries ℝ
local notation "diff" => PowerSeries.derivative ℝ

theorem convolution (A B : PS) (h : ℕ) :
    coeff h (A * B) = ∑ i ∈ Finset.range (h+1), coeff i A * coeff (h-i) B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem convolution_tail (A B : PS) (h : ℕ) :
    coeff h (A * B) =
      (∑ i ∈ Finset.range h, coeff (i+1) A * coeff (h-(i+1)) B) +
      coeff 0 A * coeff h B := by
  rw [convolution, Finset.sum_range_succ', Nat.sub_zero]

/-- The quotient recurrence, valid also at h=0 (the sum is empty). -/
theorem quotient_coeff (N D : PS) (hD : constantCoeff D ≠ 0) (h : ℕ) :
    coeff h (N * D⁻¹) =
      (coeff h N - ∑ i ∈ Finset.range h, coeff (i+1) D *
              coeff (h-(i+1)) (N * D⁻¹)) / coeff 0 D := by
  have hs : D * (N * D⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel D hD, mul_one]
  have h₀ : coeff 0 D ≠ 0 := by simpa using hD
  have eq := congrArg (coeff h) hs
  rw [convolution_tail] at eq
  rw [eq_div_iff h₀]
  linear_combination eq

/-- Finite initial segments suffice. -/
theorem quotient_exact (N D : PS) (hD : constantCoeff D ≠ 0) (R : ℕ → ℝ) (n : ℕ)
    (hr : ∀ h < n, R h =
      (coeff h N - ∑ i ∈ Finset.range h, coeff (i+1) D * R (h-(i+1))) / coeff 0 D) :
    ∀ h < n, R h = coeff h (N * D⁻¹) := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hn
    rw [hr h hn, quotient_coeff N D hD h]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ih (h-(i+1)) (by omega) (by omega)]

/-- For the wall series with a critical point at zero, remove the double zero
of the level deficit. -/
theorem exists_beta (f : PS) (hf : coeff 1 f = 0) :
    ∃ β : PS, X^2 * β = C (constantCoeff f) - f := by
  refine ⟨mk (fun i => -coeff (i+2) f), ?_⟩
  ext n
  rw [coeff_X_pow_mul', map_sub, coeff_C]
  by_cases hn : 2 ≤ n
  · rw [if_pos hn, if_neg (by omega), coeff_mk, Nat.sub_add_cancel hn, zero_sub]
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [hf]

/-- Extract the coefficients from the derivative of the wall level. -/
theorem beta_coeff (f β : PS) (hf : X^2 * β = C (constantCoeff f) - f) (h : ℕ) :
    coeff h β = -coeff (h+1) (diff f) / ((h:ℝ)+2) := by
  have eq := congrArg (coeff (h+2)) hf
  rw [coeff_X_pow_mul, map_sub, coeff_C, if_neg (by omega), zero_sub] at eq
  rw [eq, coeff_derivative, show h+1+1=h+2 by omega, Nat.cast_add, Nat.cast_one,
    eq_div_iff (by positivity : (h:ℝ)+2 ≠ 0)]
  ring

/-- A positive constant coefficient suffices for a unique positive formal square root. -/
theorem exists_sqrt (β : PS) (hβ : 0 < constantCoeff β) :
    ∃! B : PS, 0 < constantCoeff B ∧ B^2 = β := by
  let a := Real.sqrt (constantCoeff β)
  have ha : 0 < a := Real.sqrt_pos.mpr hβ
  have ha₂ : a^2 = constantCoeff β := Real.sq_sqrt hβ.le
  let p : PS := X * (X + C (2*a))
  have hp : constantCoeff p = 0 := by simp [p]
  have hp₁ : IsUnit (coeff 1 p) := by
    change IsUnit (coeff (0+1) (X * (X + C (2*a))))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      map_add, constantCoeff_X, constantCoeff_C, zero_add]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  let q := p.substInvOfIsUnit hp₁
  have hq : constantCoeff q = 0 := constantCoeff_substInvOfIsUnit _ _
  let w := β - (C a)^2
  have hw : constantCoeff w = 0 := by simp [w, ha₂]
  let z := q.subst w
  have hz : constantCoeff z = 0 := constantCoeff_subst_eq_zero hw q hq
  have hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  have hi : p.subst q = X := subst_substInvOfIsUnit_right p hp hp₁
  have eq : p.subst z = w := by
    rw [show z = q.subst w from rfl, ← subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero' hq) (HasSubst.of_constantCoeff_zero' hw),
      hi, subst_X (HasSubst.of_constantCoeff_zero' hw)]
  rw [show p = X * (X + C (2*a)) from rfl, subst_mul hs, subst_add hs,
    subst_X hs, subst_C] at eq
  change z * (z + C (2*a)) = β - (C a)^2 at eq
  have hB : 0 < constantCoeff (C a + z) ∧ (C a + z)^2 = β := by
    constructor
    · simpa [hz] using ha
    · rw [map_mul, map_ofNat] at eq
      linear_combination eq
  refine ⟨C a + z, hB, ?_⟩
  intro y hy
  have he : (y - (C a + z)) * (y + (C a + z)) = 0 := by
    linear_combination hy.2 - hB.2
  have hn : y + (C a + z) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    rw [map_add, map_zero] at hc
    exact (add_pos hy.1 hB.1).ne' hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)

/-- The Euler operator multiplies the coefficient at degree h by h. -/
def euler (A : PS) : PS := X * diff A

theorem coeff_euler (A : PS) (h : ℕ) :
    coeff h (euler A) = (h : ℝ) * coeff h A := by
  cases h with
  | zero => simp [euler]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The differential identity 2βP' = -(2k+1)β'P for β=B². -/
theorem power_derivative (B : PS) (hb : constantCoeff B ≠ 0) (k : ℕ) :
    2 * B^2 * diff (B⁻¹^(2*k+1)) =
      -(2*(k:PS)+1) * diff (B^2) * B⁻¹^(2*k+1) := by
  rw [derivative_pow, derivative_pow, derivative_inv', Nat.add_sub_cancel,
    pow_succ B⁻¹ (2*k)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  have eq := PowerSeries.mul_inv_cancel B hb
  linear_combination -2 * (2*(k:PS)+1) * B * B⁻¹^(2*k) * B⁻¹ * diff B * eq

theorem power_euler (B : PS) (hb : constantCoeff B ≠ 0) (k : ℕ) :
    C (2 : ℝ) * euler (B^2 * B⁻¹^(2*k+1)) =
      C (1-2*(k:ℝ)) * (euler (B^2) * B⁻¹^(2*k+1)) := by
  have hd := power_derivative B hb k
  unfold euler
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, map_sub, map_mul, map_one, map_natCast, map_ofNat]
  linear_combination (X : PS) * hd

theorem power_initial (B : PS) (hb : 0 < constantCoeff B) (k : ℕ) :
    coeff 0 (B⁻¹^(2*k+1)) =
      (Real.sqrt (coeff 0 (B^2)))⁻¹ * (coeff 0 (B^2))⁻¹^k := by
  simp only [coeff_zero_eq_constantCoeff, map_pow, map_mul, constantCoeff_inv,
    Real.sqrt_sq hb.le, pow_add, pow_one, pow_mul, inv_pow]
  rw [mul_comm]

/-- Isolate the degree-h term after taking coefficients of the Euler identity. -/
theorem power_coeff_of_euler (β P : PS) (k h : ℕ) (hb : coeff 0 β ≠ 0)
    (hh : h ≠ 0)
    (hE : C (2 : ℝ) * euler (β * P) =
      C (1-2*(k:ℝ)) * (euler β * P)) :
    coeff h P =
      (∑ i ∈ Finset.range h, ((1-2*(k:ℝ))*((i:ℝ)+1)-2*(h:ℝ)) *
        ((coeff 0 β)⁻¹ * coeff (i+1) β) * coeff (h-(i+1)) P) / (2*(h:ℝ)) := by
  have eq := congrArg (coeff h) hE
  rw [coeff_C_mul, coeff_C_mul, coeff_euler, convolution_tail, convolution_tail] at eq
  simp only [coeff_euler, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at eq
  have hd : 2*(h:ℝ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hh)
  rw [eq_div_iff hd]
  apply (mul_left_cancel₀ hb)
  rw [Finset.mul_sum]
  have term (i : ℕ) :
      coeff 0 β * (((1-2*(k:ℝ))*((i:ℝ)+1)-2*(h:ℝ)) *
        ((coeff 0 β)⁻¹ * coeff (i+1) β) * coeff (h-(i+1)) P) =
        (1-2*(k:ℝ)) * (((i:ℝ)+1) * coeff (i+1) β * coeff (h-(i+1)) P) -
        (2*(h:ℝ)) * (coeff (i+1) β * coeff (h-(i+1)) P) := by
    linear_combination (((1-2*(k:ℝ))*((i:ℝ)+1)-2*(h:ℝ)) * coeff (i+1) β *
      coeff (h-(i+1)) P) * mul_inv_cancel₀ hb
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination eq

theorem power_coeff (B : PS) (hb : constantCoeff B ≠ 0) (k h : ℕ) (hh : h ≠ 0) :
    coeff h (B⁻¹^(2*k+1)) =
      (∑ i ∈ Finset.range h, ((1-2*(k:ℝ))*((i:ℝ)+1)-2*(h:ℝ)) *
        ((coeff 0 (B^2))⁻¹ * coeff (i+1) (B^2)) *
        coeff (h-(i+1)) (B⁻¹^(2*k+1))) / (2*(h:ℝ)) := by
  exact power_coeff_of_euler (B^2) (B⁻¹^(2*k+1)) k h
    (by rw [coeff_zero_eq_constantCoeff, map_pow]; exact pow_ne_zero _ hb) hh
    (power_euler B hb k)

/-- Agreement with the first n terms of the negative half-integer power. -/
theorem power_exact (β B : PS) (hs : B^2 = β) (hb : 0 < constantCoeff B)
    (k : ℕ) (P : ℕ → ℝ) (n : ℕ)
    (h₀ : P 0 = (Real.sqrt (coeff 0 β))⁻¹ * (coeff 0 β)⁻¹^k)
    (hr : ∀ h < n, h ≠ 0 → P h =
      (∑ i ∈ Finset.range h, ((1-2*(k:ℝ))*((i:ℝ)+1)-2*(h:ℝ)) *
        ((coeff 0 β)⁻¹ * coeff (i+1) β) * P (h-(i+1))) / (2*(h:ℝ))) :
    ∀ h < n, P h = coeff h (B⁻¹^(2*k+1)) := by
  subst β
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hn
    by_cases hh : h = 0
    · rw [hh, h₀, power_initial B hb k]
    rw [hr h hn hh, power_coeff B hb.ne' k h hh]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ih (h-(i+1)) (by omega) (by omega)]


end
end Quartic75.Powers
