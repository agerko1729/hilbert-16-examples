import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Coefficients after a change of variable in a formal one-form

Put r = X B(X). If H(X)dX = J(r)dr and B(0) ≠ 0,
then [r^n]J = [X^n]H / B^(n+1), where the division is inside
the coefficient extraction. This is the Lagrange inversion step
for the cap, with B the square root of β.
-/
namespace Quartic75.Lagrange
noncomputable section
open PowerSeries
local notation "PS" => PowerSeries ℝ
local notation "D" => PowerSeries.derivative ℝ
local notation "X₀" => (PowerSeries.X : PS)

theorem differential (B : PS) : D (X₀ * B) = B + X₀ * D B := by
  rw [Derivation.leibniz, derivative_X]
  simp [smul_eq_mul, add_comm]

private lemma off_diagonal (B : PS) (hb : constantCoeff B ≠ 0) (k : ℕ) :
    coeff (k+1) (D (X₀ * B) * B⁻¹^(k+2)) = 0 := by
  have he : ((k+1:ℕ) : PS) * (D (X₀ * B) * B⁻¹^(k+2)) =
      ((k+1:ℕ) : PS) * (B⁻¹^(k+1)) - X₀ * D (B⁻¹^(k+1)) := by
    rw [differential, derivative_pow, derivative_inv']
    rw [show k+1-1=k by omega, pow_add B⁻¹ k 2, pow_succ B⁻¹ k]
    have hc := PowerSeries.mul_inv_cancel B hb
    linear_combination ((k+1:ℕ) : PS) * B⁻¹^k * B⁻¹ * hc
  have h := congrArg (coeff (k+1)) he
  rw [← map_natCast (C : ℝ →+* PS) (k+1), coeff_C_mul, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one] at h
  have hp : (k:ℝ)+1 ≠ 0 := by positivity
  apply (mul_eq_zero.mp ?_).resolve_left hp
  rw [h, mul_comm, sub_self]

private lemma diagonal (B : PS) (hb : constantCoeff B ≠ 0) (m j : ℕ) :
    coeff (m+j) ((X₀ * B)^j * D (X₀ * B) * B⁻¹^(m+j+1)) = if m = 0 then 1 else 0 := by
  have he : (X₀ * B)^j * D (X₀ * B) * B⁻¹^(m+j+1) =
      X₀^j * (D (X₀ * B) * B⁻¹^(m+1)) := by
    rw [mul_pow, show m+j+1 = j+(m+1) by omega, pow_add]
    rw [show X₀^j * B^j * D (X₀ * B) * (B⁻¹^j * B⁻¹^(m+1)) =
      X₀^j * (D (X₀ * B) * B⁻¹^(m+1)) * (B^j * B⁻¹^j) by ring]
    rw [← mul_pow, PowerSeries.mul_inv_cancel B hb, one_pow, mul_one]
  rw [he, coeff_X_pow_mul]
  cases m with
  | zero =>
    rw [differential]
    simp only [Nat.zero_add, pow_one, add_mul, PowerSeries.mul_inv_cancel B hb,
      mul_assoc, map_add, coeff_zero_X_mul, add_zero, coeff_one, if_true]
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false]
    exact off_diagonal B hb k

private lemma truncate_subst (B J Y : PS) (n : ℕ) :
    coeff n (J.subst (X₀ * B) * Y) =
    ∑ j ∈ Finset.range (n+1), coeff j J * coeff n ((X₀ * B)^j * Y) := by
  have hs : HasSubst (X₀ * B) := HasSubst.of_constantCoeff_zero' (by simp)
  let Z : PS := ∑ j ∈ Finset.range (n+1), C (coeff j J) * (X₀ * B)^j
  have hz (i : ℕ) (hi : i ≤ n) : coeff i (J.subst (X₀ * B)) = coeff i Z := by
    rw [coeff_subst' hs]
    simp only [Z, map_sum, coeff_C_mul, smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    change coeff j J * coeff i ((X₀ * B)^j) ≠ 0 at hj
    change j ∈ Finset.range (n+1)
    rw [Finset.mem_range]
    by_contra h
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero] at hj
    exact hj rfl
  trans coeff n (Z * Y)
  · rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hz p.1 (by have := Finset.mem_antidiagonal.mp hp; omega)]
  · simp only [Z, Finset.sum_mul, map_sum, mul_assoc, coeff_C_mul]

/-- Pullback of a formal one-form by the parameter `X * B`. -/
theorem pullback (B J : PS) (hb : constantCoeff B ≠ 0) (n : ℕ) :
    coeff n (J.subst (X₀ * B) * D (X₀ * B) * B⁻¹^(n+1)) = coeff n J := by
  rw [mul_assoc, truncate_subst, Finset.sum_eq_single n]
  · simpa [← mul_assoc] using
      congrArg (fun z => coeff n J * z) (diagonal B hb 0 n)
  · intro j hj hj'
    have hjn : j < n := by rw [Finset.mem_range] at hj; omega
    have hd := diagonal B hb (n-j) j
    rw [Nat.sub_add_cancel hjn.le, if_neg (by omega)] at hd
    rw [← mul_assoc, hd, mul_zero]
  · simp

/-- An inverse of the local parameter always exists as a formal series. -/
theorem parameter_invertible (B : PS) (hb : constantCoeff B ≠ 0) :
    ∃ y : PS, constantCoeff y = 0 ∧ y.subst (X₀ * B) = X₀ ∧
      (X₀ * B).subst y = X₀ := by
  have h₀ : constantCoeff (X₀ * B) = 0 := by simp
  have h₁ : IsUnit (coeff 1 (X₀ * B)) := by
    rw [show (1:ℕ) = 0 + 1 by rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    exact isUnit_iff_ne_zero.mpr hb
  exact ⟨(X₀ * B).substInvOfIsUnit h₁, constantCoeff_substInvOfIsUnit _ _,
    subst_substInvOfIsUnit_left _ h₀ h₁, subst_substInvOfIsUnit_right _ h₀ h₁⟩

/-- The coefficient formula for the inverse parameter, including its Jacobian. -/
theorem inverse_formula (B H y : PS) (hb : constantCoeff B ≠ 0)
    (hy : constantCoeff y = 0) (hi : y.subst (X₀ * B) = X₀) (n : ℕ) :
    coeff n (H.subst y * D y) = coeff n (H * B⁻¹^(n+1)) := by
  have hs : HasSubst (X₀ * B) := HasSubst.of_constantCoeff_zero' (by simp)
  have hd : (D y).subst (X₀ * B) * D (X₀ * B) = 1 := by
    rw [← derivative_subst ℝ hs, hi, derivative_X]
  rw [← pullback B _ hb n, subst_mul hs, subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' hy) hs, hi, X_subst, mul_assoc H, hd, mul_one]


end
end Quartic75.Lagrange
