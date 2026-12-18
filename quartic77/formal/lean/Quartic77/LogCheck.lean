import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational bounds for logarithms

Both comparisons reduce to lower bounds on an exponential.
Start with the tangent bound at zero and square 60 times,
rounding down after each squaring.
-/
namespace Low77
set_option autoImplicit false
namespace ExpCheck

def S : ℤ := 2^250

theorem hS : 0 < S := by unfold S; positivity
theorem hSr : (0:ℝ) < S := Int.cast_pos.mpr hS

def squares : ℕ → ℤ → ℤ
  | 0,x => x
  | k+1,x => squares k (x*x / S)

def expLow (a b : ℤ) := squares 60 (max 0 (S+(a*S)/(b*2^60)))

private theorem floor_le {a b : ℤ} (hb : 0 < b) : (↑(a/b):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (Int.cast_pos.mpr hb)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem sq_le (k : ℕ) {x : ℤ} {f : ℝ} (hx : 0 ≤ x) (he : (x:ℝ) ≤ S*Real.exp f) :
    (squares k x : ℝ) ≤ S*Real.exp (2^k*f) := by
  induction k generalizing x f with
  | zero => simpa only [squares,pow_zero,one_mul] using he
  | succ k ih =>
    have hp : 0 ≤ x*x/S := Int.ediv_nonneg (mul_nonneg hx hx) hS.le
    have h : (↑(x*x/S):ℝ) ≤ S*Real.exp (f+f) := by
      refine (floor_le hS).trans ?_
      rw [Int.cast_mul,Real.exp_add,div_le_iff₀ hSr]
      exact (mul_self_le_mul_self (show (0:ℝ) ≤ x by exact_mod_cast hx) he).trans_eq (by ring)
    rw [squares,pow_succ,show (2:ℝ)^k*2*f = 2^k*(f+f) by ring]
    exact ih hp h

theorem low (a : ℤ) {b : ℤ} (hb : 0 < b) : (expLow a b:ℝ) ≤ S*Real.exp ((a:ℝ)/b) := by
  let f := (a:ℝ)/((b:ℝ)*2^60)
  have he : (2:ℝ)^60*f = (a:ℝ)/b := by unfold f; ring
  have hs : 0 < b*2^60 := by positivity
  have hm : (↑(a*S/(b*2^60):ℤ):ℝ) ≤ S*f := by
    refine (floor_le hs).trans_eq ?_
    push_cast
    unfold f
    ring
  rw [expLow,← he]
  apply sq_le _ (le_max_left _ _)
  rw [Int.cast_max,Int.cast_zero,Int.cast_add]
  refine max_le (mul_nonneg hSr.le (Real.exp_pos _).le) ?_
  linarith only [hm,mul_le_mul_of_nonneg_left (Real.add_one_le_exp f) hSr.le]

end ExpCheck
open ExpCheck (S expLow)

def LogOK (l r n u v m : ℤ) : Prop :=
  0 < l ∧ 0 < n ∧ 0 < m ∧ S*n ≤ l*expLow (-u) m ∧ S*r ≤ n*expLow v m
  deriving Decidable

theorem LogOK.bounds {l r n u v m : ℤ} (P : LogOK l r n u v m) {x : ℝ}
    (hx : (l:ℝ)/n ≤ x ∧ x ≤ (r:ℝ)/n) : (u:ℝ)/m ≤ Real.log x ∧ Real.log x ≤ (v:ℝ)/m := by
  obtain ⟨hl,hn,hm,ha,hb⟩ := P
  have hl' : (0:ℝ) < l := Int.cast_pos.mpr hl
  have hn' : (0:ℝ) < n := Int.cast_pos.mpr hn
  have hp := (div_pos hl' hn').trans_le hx.1
  have aux (a b c : ℤ) (hb : 0 < b) (hc : S*a ≤ b*expLow c m) :
      (a:ℝ)/b ≤ Real.exp ((c:ℝ)/m) := by
    have hh : (S:ℝ)*(a:ℝ) ≤ (b:ℝ)*(expLow c m:ℝ) := by exact_mod_cast hc
    apply (div_le_iff₀ (Int.cast_pos.mpr hb)).mpr
    apply le_of_mul_le_mul_left _ ExpCheck.hSr
    exact (hh.trans (mul_le_mul_of_nonneg_left (ExpCheck.low c hm)
      (Int.cast_pos.mpr hb).le)).trans_eq (by ring)
  constructor
  · have he : (1:ℝ)/x ≤ Real.exp ((-u:ℤ)/ (m:ℝ)) := by
      refine (one_div_le_one_div_of_le (div_pos hl' hn') hx.1).trans ?_
      rw [one_div,inv_div]
      exact aux n l (-u) hl ha
    rw [Int.cast_neg,neg_div,one_div,← Real.log_le_iff_le_exp (inv_pos.mpr hp),Real.log_inv] at he
    exact neg_le_neg_iff.mp he
  · exact (Real.log_le_iff_le_exp hp).mpr (hx.2.trans (aux r n v hn hb))

set_option maxRecDepth 8192 in
example : LogOK 2 2 1 693147180559 693147180560 (10^12) := by decide +kernel


end Low77
