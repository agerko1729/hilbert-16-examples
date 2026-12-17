import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact rational data

Prefix and suffix together encode a finite decimal. The suffix is
stored in decimal strings to preserve the long entries literally.
Only the prefix is needed for the coefficient bounds. The generator
also checks that every character in each suffix is an ASCII digit.
-/
namespace Quartic75
namespace Data

/-- Numerical value of an ASCII decimal digit. -/
def digit (c : Char) : ℕ := (c.toNat - '0'.toNat) % 10

/-- The finite decimal fraction whose digits are listed in order. -/
def fraction : List Char → ℚ
  | [] => 0
  | c :: l => (digit c + fraction l) / 10

theorem fraction_bounds (l : List Char) : 0 ≤ fraction l ∧ fraction l < 1 := by
  induction l with
  | nil => norm_num [fraction]
  | cons c l ih =>
    have hd : digit c ≤ 9 := by unfold digit; omega
    have hd' : (digit c : ℚ) ≤ 9 := Nat.cast_le.mpr hd
    have hd'' : (0:ℚ) ≤ digit c := Nat.cast_nonneg _
    simp only [fraction]
    constructor <;> linarith [ih.1, ih.2]

/-- An unsigned entry, split after 30 decimal places. -/
def decimal (k : ℕ) (suffix : List String) : ℚ :=
  (k + fraction (suffix.flatMap String.toList)) / 1000000000000000000000000000000

theorem decimal_bounds (k : ℕ) (suffix : List String) :
    (k : ℚ) / 1000000000000000000000000000000 ≤ decimal k suffix ∧
    decimal k suffix ≤ (k+1 : ℚ) / 1000000000000000000000000000000 := by
  obtain ⟨hl, hu⟩ := fraction_bounds (suffix.flatMap String.toList)
  unfold decimal
  constructor <;> linarith

/-- The perturbation, stored symbolically so that no large power is evaluated. -/
def eps : ℚ := (1/10)^50000000

theorem eps_pos : 0 < eps := pow_pos (by norm_num) _

theorem eps_small : eps < (1/10 : ℚ)^30 :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)

/-- Common tolerance for both analytic error estimates. -/
def tol : ℚ := (1/10)^50000

theorem eps_eq : eps = tol^1000 := by
  unfold eps tol
  rw [← pow_mul]

theorem eps_lt_tol_pow : eps < tol^20 := by
  unfold eps tol
  rw [← pow_mul]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)

end Data
end Quartic75
