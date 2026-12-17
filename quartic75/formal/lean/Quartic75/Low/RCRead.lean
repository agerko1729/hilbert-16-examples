import Quartic75.Low.RCBox
import Quartic75.FieldData

/-! # Reading every block of a signed finite decimal

The whole numerator and number of places are checked in the kernel.
Rational reductions at each individual decimal digit are unnecessary.
-/
namespace EllipseRef.Input
open Quartic75.Data (decimal fraction digit)
set_option autoImplicit false

private def block (n : ℕ) (cs : List Char) :=
  cs.foldl (fun k c => 10*k + digit c) n

private theorem scaled (n : ℕ) (cs tail : List Char) :
    (n + fraction (cs ++ tail)) * 10 ^ cs.length =
      block n cs + fraction tail := by
  induction cs generalizing n with
  | nil => simp [block]
  | cons c cs ih =>
    have h : block n (c :: cs) = block (10*n + digit c) cs := rfl
    rw [List.cons_append,List.length_cons,fraction,h,pow_succ,← ih]
    push_cast
    ring

def read (n : ℕ) : List String → ℕ
  | [] => n
  | s::rest => read (n*10^s.toList.length+block 0 s.toList) rest

def places : List String → ℕ
  | [] => 0
  | s::rest => s.toList.length + places rest

private theorem read_eq (n : ℕ) (ss : List String) :
    (n + fraction (ss.flatMap String.toList)) * 10^(places ss) =
      (read n ss:ℚ) := by
  induction ss generalizing n with
  | nil => simp [fraction,read,places]
  | cons s ss ih =>
    have he := scaled 0 s.toList (ss.flatMap String.toList)
    simp only [Nat.cast_zero,zero_add] at he
    rw [read,← ih,List.flatMap_cons,places,pow_add,← mul_assoc,add_mul,he]
    push_cast
    ring

theorem verified {n : ℕ} {ss : List String} {N D : ℤ}
    (hn : (read n ss : ℤ) = N) (hd : (10:ℤ)^(30+places ss) = D) :
    (decimal n ss:ℝ) = (N:ℝ) / D := by
  have h : decimal n ss = (read n ss : ℚ)/(10:ℚ)^(30+places ss) := by
    rw [eq_div_iff (by positivity), decimal, pow_add,← mul_assoc]
    have h30 : (10:ℚ)^30 = 1000000000000000000000000000000 := by norm_num
    rw [h30,div_mul_cancel₀ _ (by norm_num),read_eq]
  rw [← hn,← hd,h]
  push_cast
  rfl

def round (n d : ℤ) := S*n / d

theorem round_fit {x : ℝ} {n d : ℤ} (h : x = (n:ℝ) / d) (hd : 0 < d) :
    |(S:ℝ)*x - (round n d : ℝ)| ≤ 1 := by
  have ha : round n d * d ≤ S*n := Int.ediv_mul_le _ hd.ne'
  have hb : S*n < (round n d+1)*d := by
    have he := Int.ediv_mul_add_emod (S*n) d
    have hj := Int.emod_lt_of_pos (S*n) hd
    unfold round
    linarith only [he,hj]
  have hp : (0:ℝ) < d := Int.cast_pos.mpr hd
  have hl : (round n d : ℝ) ≤ ((S:ℝ)*n)/d :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast ha)
  have hu : ((S:ℝ)*n)/d < (round n d : ℝ)+1 :=
    (div_lt_iff₀ hp).mpr (by exact_mod_cast hb)
  rw [h,← mul_div_assoc,abs_le]
  constructor <;> linarith only [hl,hu]

theorem negate_fit {x : ℝ} {n : ℤ} (h : |(S:ℝ)*x - (n:ℝ)| ≤ 1) :
    |(S:ℝ)*(-x) - ((-n:ℤ):ℝ)| ≤ 1 := by
  rw [Int.cast_neg,mul_neg,show -(↑S*x)-(-↑n) = -((S:ℝ)*x-↑n) by ring,abs_neg]
  exact h

end EllipseRef.Input
