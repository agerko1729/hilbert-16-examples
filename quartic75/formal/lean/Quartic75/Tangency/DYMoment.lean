import Quartic75.Tangency.DYRowPower
import Quartic75.Tangency.DYWall
import Quartic75.Tangency.DYCheck
import Quartic75.Tangency.DYBeta
import Quartic75.Tangency.DYLagrange
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.RingTheory.Binomial

/-!
# Formal moments of the short chord

The integer square-root recurrence is exact, even for arbitrarily
large indices. Its terms after the first are signed multiples of
Catalan numbers. The factorial weights are the real integrals
evaluated in DYBeta.
-/

namespace ChordFormula
noncomputable section
open PowerSeries
local notation "PS" => PowerSeries ℝ
local notation "diff" => PowerSeries.derivative ℝ

private theorem catalan_step (n : ℕ) :
    (n+2) * catalan (n+1) = 2*(2*n+1)*catalan n := by
  have e := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n+1),
      ← succ_mul_catalan_eq_centralBinom n] at e
  apply mul_left_cancel₀ (by omega : n+1 ≠ 0)
  rw [e]
  ring

private def signedCatalan : ℕ → ℤ
  | 0 => 1
  | n+1 => 2*(-1)^n*catalan n

private theorem signedCatalan_step (n : ℕ) :
    ((n:ℤ)+1) * signedCatalan (n+1) = (2-4*(n:ℤ)) * signedCatalan n := by
  cases n with
  | zero => simp [signedCatalan]
  | succ n =>
    have e : ((n:ℤ)+2)*catalan (n+1) = 2*(2*(n:ℤ)+1)*catalan n := by
      exact_mod_cast catalan_step n
    simp only [signedCatalan, Nat.cast_succ, pow_succ]
    linear_combination -2*(-1:ℤ)^n * e

private theorem halfBinom_catalan (n : ℕ) : halfBinom n = signedCatalan n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [halfBinom, ih]
    push_cast
    rw [show (6:ℤ)-4*((n:ℤ)+1)=2-4*n by ring, ← signedCatalan_step,
        Int.mul_ediv_cancel_left _ (by omega)]

theorem halfBinom_cast (n : ℕ) :
    (halfBinom n : ℝ) = 4^n * Ring.choose (1/2:ℝ) n := by
  rw [halfBinom_catalan]
  induction n with
  | zero => simp [signedCatalan]
  | succ n ih =>
    have h : ((n:ℝ)+1) * (signedCatalan (n+1):ℝ) =
        (2-4*(n:ℝ)) * (signedCatalan n : ℝ) := by
      exact_mod_cast signedCatalan_step n
    have e := Ring.choose_smul_choose (1/2:ℝ) (Nat.le_succ n)
    rw [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] at e
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    rw [h, ih, pow_succ]
    linear_combination -4^(n+1) * e

theorem mterm_val (j : ℕ) : (mterm j).val = m.val^j / (j.factorial:ℝ) := by
  induction j with
  | zero => simp [mterm]
  | succ j ih =>
    rw [mterm, Term.val_divide, Term.val_mul, ih, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    ring

private theorem range_sum (n : ℕ) (s : ℕ → ℤ) :
    ((List.range n).map s).sum = ∑ i ∈ Finset.range n, s i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem gamma_cast (j l : ℕ) :
    (gamma j l:ℝ) = ∑ r ∈ Finset.range (l+1),
      (-1:ℝ)^(l-r) * l.choose r * (1-(r:ℝ))^j := by
  rw [gamma, range_sum]
  push_cast
  rfl

/-- Coefficient of order j in the finite binomial prescription, for
the series F' and B_l in the wall coordinate. Used at j ≥ 1. -/
def mode (f : PS) (b : ℕ → PS) (j : ℕ) : PS :=
  C (m.val^j / (j.factorial:ℝ)) *
    (∑ l ∈ Finset.range (j+1), C (Ring.choose (1/2:ℝ) l * (gamma j l:ℝ)) * b l) -
    if j=1 then f else 0

private theorem sum_dot (b : ℕ → PS) (k j : ℕ)
    (hb : ∀ l ≤ j, Agrees (B (2*k+1) l) (b l) (2*k+1)) :
    ((sumN (j+1) fun l =>
        Term.int (4^(j-l) * gamma j l * halfBinom l) * dot k (B (2*k+1) l)).divide (4^j)).val =
      coeff (2*k) ((∑ l ∈ Finset.range (j+1),
        C (Ring.choose (1/2:ℝ) l * (gamma j l:ℝ)) * b l) * wallRoot⁻¹^(2*k+1)) := by
  rw [Term.val_divide, val_sumN, Finset.sum_div, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hj : l ≤ j := by simpa using hl
  rw [Term.val_mul, Term.val_int, dot_power k _ _ (hb l hj), mul_assoc (C _), coeff_C_mul]
  push_cast
  rw [halfBinom_cast, show (4:ℝ)^j = 4^(j-l)*4^l by rw [← pow_add, Nat.sub_add_cancel hj]]
  field_simp

theorem weightedMoment_of_agrees (f : PS) (b : ℕ → PS) (k j : ℕ)
    (hf : Agrees (Fp (2*k+1)) f (2*k+1))
    (hb : ∀ l ≤ j, Agrees (B (2*k+1) l) (b l) (2*k+1)) :
    (weightedMoment k j).val =
      Beta.weight k j * coeff (2*k) (mode f b j * wallRoot⁻¹^(2*k+1)) := by
  let t := mterm j * (sumN (j+1) fun l =>
        Term.int (4^(j-l) * gamma j l * halfBinom l) * dot k (B (2*k+1) l)).divide (4^j)
  have ht : (if j=1 then t - dot k (Fp (2*k+1)) else t).val =
      coeff (2*k) (mode f b j * wallRoot⁻¹^(2*k+1)) := by
    unfold mode
    rw [sub_mul, map_sub, mul_assoc, coeff_C_mul, ← sum_dot b k j hb, ← mterm_val,
        ← Term.val_mul]
    split_ifs
    · rw [Term.val_sub, dot_power k _ _ hf]
    · rw [zero_mul, map_zero, sub_zero]
  let a := 2^(2*j+1) * (2*k).factorial * j.factorial * (k+j).factorial
  let z := k.factorial * (2*k+2*j+1).factorial
  change ((Term.int a * (if j=1 then t-dot k (Fp (2*k+1)) else t)).divide z).val =
    ((a:ℕ):ℝ)/((z:ℕ):ℝ) * _
  rw [Term.val_divide, Term.val_mul, Term.val_int, Int.cast_natCast, ht]
  ring

/-- Formal series of the rational expression L_j in powers of x-ξ. -/
def wallL (j : ℕ) : PS := mode (diff wallF) wallB j

theorem weightedMoment_power (k j : ℕ) :
    (weightedMoment k j).val =
      Beta.weight k j * coeff (2*k) (wallL j * wallRoot⁻¹^(2*k+1)) :=
  weightedMoment_of_agrees _ _ k j (Fp_agrees _) (fun l _ => B_agrees _ l)

theorem weightedMoment_inverse (k j : ℕ) (y : PS) (hy : constantCoeff y = 0)
    (hi : y.subst (PowerSeries.X * wallRoot) = PowerSeries.X) :
    (weightedMoment k j).val =
      Beta.weight k j * coeff (2*k) ((wallL j).subst y * diff y) := by
  rw [Quartic75.Lagrange.inverse_formula wallRoot _ y wallRoot_ok.1.ne' hy hi]
  exact weightedMoment_power k j

/-- The formal one-form in the inverse coordinate, including its Jacobian. -/
def chordForm (j : ℕ) : PS := (wallL j).subst wallY * diff wallY

theorem weightedMoment_form (k j : ℕ) :
    (weightedMoment k j).val = Beta.weight k j * coeff (2*k) (chordForm j) :=
  weightedMoment_inverse k j wallY wallY_ok.1 wallY_ok.2.1

theorem coefficient_power (n : ℕ) :
    coefficient n = ∑ k ∈ Finset.range n,
      Beta.weight k (n-k) * coeff (2*k) (wallL (n-k) * wallRoot⁻¹^(2*k+1)) := by
  simp only [coefficient, val_sumN, weightedMoment_power]

theorem coefficient_form (n : ℕ) :
    coefficient n = ∑ k ∈ Finset.range n,
      Beta.weight k (n-k) * coeff (2*k) (chordForm (n-k)) := by
  simp only [coefficient, val_sumN, weightedMoment_form]

open MeasureTheory
open scoped Interval

/-- Integrating the terms of weighted degree 2n gives the coefficient
computed by the row algorithm, multiplied by v^(2n+1). -/
theorem coefficient_integral (v : ℝ) (n : ℕ) :
    (∫ r in -v..v, ∑ k ∈ Finset.range n,
      coeff (2*k) (chordForm (n-k)) * (r^(2*k) * (v^2-r^2)^(n-k))) =
        coefficient n * v^(2*n+1) := by
  rw [coefficient_form]
  exact Beta.integral_diagonal v n (fun k j => coeff (2*k) (chordForm j))

/-- The twelve enclosed values are the formal moments at the exact
contact. Convergence to the analytic chord is a separate question. -/
theorem raw_form (i : Fin 12) :
    Dyadic.Result.raw (2*i.val+3) = ∑ k ∈ Finset.range (i.val+1),
      Beta.weight k (i.val+1-k) * coeff (2*k) (chordForm (i.val+1-k)) := by
  rw [← agreement i, coefficient_form]


end
end ChordFormula
