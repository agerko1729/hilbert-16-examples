import Quartic75.Tangency.DYFullOdd
import Mathlib.Data.Nat.Choose.Bounds
import Quartic75.ChebSeries
import Mathlib.Data.Nat.Choose.Sum

/-!
# Changing the origin for the full-oval test

The coefficients q,o refer to a polynomial in 1+z. We shift
the errors from the known coefficients of T₁₆(x−1) to z.
-/
namespace Quartic75.Shift
noncomputable section
open Finset

def evenTarget : Fin 12 → ℝ :=
  ![1,10880,1612416,30098432,125520384,145080320,47923200,3801088,32768,0,0,0]

def oddTarget : Fin 12 → ℝ :=
  ![-256,-182784,-8599552,-72765440,-157515776,-97976320,-16515072,-524288,0,0,0,0]

def poly (q o : Fin 12 → ℝ) (z : ℝ) :=
  ∑ i : Fin 12, (q i*(1+z)^(2*i.val) + o i*(1+z)^(2*i.val+1))

def bin (q o : Fin 12 → ℝ) (j : Fin 24) :=
  ∑ i : Fin 12, (q i * (2*i.val).choose j.val +
                   o i * (2*i.val+1).choose j.val)

def centered (q o : Fin 12 → ℝ) (j : Fin 24) :=
  Cheb.coeff j + bin (q-evenTarget) (o-oddTarget) j

set_option maxHeartbeats 1600000 in
theorem targets (z : ℝ) : poly evenTarget oddTarget z = Cheb.T16 z := by
  simp [poly, evenTarget, oddTarget, Cheb.T16, Cheb.double, Fin.sum_univ_succ]
  ring

lemma monomial (z : ℝ) (n : ℕ) (h : n < 24) :
    (∑ j : Fin 24, (n.choose j.val : ℝ)*z^j.val) = (1+z)^n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ)*z^j), add_comm, add_pow]
  simp only [one_pow, mul_one]
  rw [← sum_subset (range_mono (show n+1 ≤ 24 by omega))]
  · exact sum_congr rfl (fun _ _ => mul_comm _ _)
  · intro j _ hj
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma shift (q o : Fin 12 → ℝ) (z : ℝ) : Cheb.poly (bin q o) z = poly q o z := by
  unfold Cheb.poly bin poly
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [monomial z (2*i.val) (by omega), monomial z (2*i.val+1) (by omega)]

theorem centered_poly (q o : Fin 12 → ℝ) (z : ℝ) :
    Cheb.poly (centered q o) z = poly q o z := by
  have he : Cheb.poly (centered q o) z =
      Cheb.poly Cheb.coeff z + Cheb.poly (bin (q-evenTarget) (o-oddTarget)) z := by
    simp [Cheb.poly, centered, add_mul, sum_add_distrib]
  rw [he, ← Cheb.T16_poly, ← targets, shift]
  unfold poly
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring


def evenBound (i : Fin 12) : ℝ := if i = 8 then 74 / 10^15 else 1 / 10^19

private lemma bound (n j : ℕ) (hn : n ≤ 23) : (n.choose j:ℝ) ≤ 8388608 := by
  have h : n.choose j ≤ 2^23 := (Nat.choose_le_two_pow n j).trans (by gcongr; norm_num)
  norm_num at h
  exact_mod_cast h

private lemma sixteen (j : ℕ) : ((16:ℕ).choose j:ℝ) ≤ 12870 := by
  have h : (16:ℕ).choose j ≤ 12870 :=
    (Nat.choose_le_middle j 16).trans (by decide +kernel)
  exact_mod_cast h

private lemma evenTerm (q : Fin 12 → ℝ)
    (hq : ∀ i, |q i - evenTarget i| ≤ evenBound i) (i : Fin 12) (j : ℕ) :
    |(q i - evenTarget i)*((2*i.val).choose j:ℝ)| ≤
      8388608/10^19 + (if i = 8 then 12870*(74/10^15) else 0) := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((2*i.val).choose j))]
  have h := hq i
  unfold evenBound at h
  by_cases hi : i = 8
  · rw [if_pos hi] at h ⊢
    have hn : 2*i.val = 16 := by rw [hi]; rfl
    rw [hn]
    have := mul_le_mul h (sixteen j) (Nat.cast_nonneg _) (by positivity)
    linarith
  · rw [if_neg hi] at h ⊢
    have := mul_le_mul h (bound (2*i.val) j (by omega)) (Nat.cast_nonneg _) (by positivity)
    linarith

/-- The odd coefficients come directly from the twelve algebraic expressions.
Only the twelve bounds on the even coefficients are inputs here. -/
theorem coefficients (q : Fin 12 → ℝ)
    (hq : ∀ i, |q i - evenTarget i| ≤ evenBound i) (j : Fin 24) :
    |centered q FullOdd.normalized j - Cheb.coeff j| ≤ 1/10^9 := by
  simp only [centered, add_sub_cancel_left, bin, Pi.sub_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 12, (2*8388608/10^19 +
        (if i = 8 then 12870*(74/10^15) else 0) : ℝ) := by
      apply sum_le_sum
      intro i _
      refine (abs_add_le _ _).trans ?_
      have he := evenTerm q hq i j.val
      have ho : |(FullOdd.normalized i - oddTarget i) * ((2*i.val+1).choose j.val : ℝ)| ≤
          8388608/10^19 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((2*i.val+1).choose j.val))]
        have h : |FullOdd.normalized i - oddTarget i| ≤ 1/10^19 := FullOdd.error i
        have := mul_le_mul h (bound (2*i.val+1) j.val (by omega)) (Nat.cast_nonneg _) (by positivity)
        linarith
      linarith
    _ ≤ 1/10^9 := by rw [sum_add_distrib]; simp; norm_num

end
end Quartic75.Shift
