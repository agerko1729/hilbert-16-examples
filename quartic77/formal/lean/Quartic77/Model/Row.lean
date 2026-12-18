import Quartic77.Model.IntegerPoly
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Positivity

/-! # Arithmetic on rows of integral coefficients -/

namespace Quartic77.Chord.Row
open Tangency.IntPoly

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

theorem plus_eval (p q : List ℤ) (x : ℝ) :
    eval (plus p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => rw [plus,eval,eval,eval,ih,Int.cast_add]; ring

def scale (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: p => a*b :: scale a p

theorem scale_eval (a : ℤ) (p : List ℤ) (x : ℝ) :
    eval (scale a p) x = (a:ℝ) * eval p x := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => rw [scale,eval,eval,ih,Int.cast_mul]; ring

def prod : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => plus (scale a q) (0 :: prod p q)

theorem prod_eval (p q : List ℤ) (x : ℝ) :
    eval (prod p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [prod,eval]
  | cons a p ih => rw [prod,plus_eval,scale_eval,eval,eval,ih,Int.cast_zero]; ring

def diff : List ℤ → List ℤ
  | [] => []
  | _ :: p => plus p (0 :: diff p)

theorem diff_eval (p : List ℤ) (x : ℝ) : eval (diff p) x = slope p x := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [diff,plus_eval,eval,slope,ih,Int.cast_zero,zero_add]

/-- Division rounded down to the nearest integer. -/
theorem ediv_bounds (a b : ℤ) (h : 0 < b) :
    (↑(a/b) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast h
  constructor
  · rw [le_div_iff₀ hp]
    exact_mod_cast Int.ediv_mul_le a h.ne'
  · rw [div_le_iff₀ hp]
    have hm := Int.emod_lt_of_pos a h
    have hh := Int.emod_add_mul_ediv a b
    have hz : a ≤ (a/b+1)*b := by linarith only [hm,hh]
    exact_mod_cast hz

def divide (d : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: p => x/d :: divide d p

theorem divide_bound (d : ℤ) (hd : 0 < d) (p : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |eval (divide d p) x - eval p x / d| ≤ p.length := by
  induction p with
  | nil => simp [divide,eval]
  | cons a p ih =>
    have he := ediv_bounds a d hd
    have hl : |(↑(a/d):ℝ) - (a:ℝ)/d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [divide,eval,eval]
    rw [show (↑(a/d):ℝ)+x*eval (divide d p) x - ((a:ℝ)+x*eval p x)/d =
        ((↑(a/d):ℝ)-(a:ℝ)/d)+x*(eval (divide d p) x - eval p x/d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hg := mul_le_mul hx ih (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
    linarith only [hl,hg]

/-- Bound a Horner step on |x| ≤ 1/d, rounding the upper bound upwards. -/
theorem step {x u v : ℝ} {a b d : ℤ} (hd : 0 < d) (hx : |x| ≤ 1/(d:ℝ))
    (ha : |u| ≤ a) (hb : |v| ≤ b) : |u+x*v| ≤ (↑(a+b/d+1):ℝ) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,Int.cast_add,Int.cast_add,Int.cast_one]
  have ht := mul_le_mul hx hb (abs_nonneg _) (by positivity)
  rw [one_div,inv_mul_eq_div] at ht
  linarith only [ht,ha,(ediv_bounds b d hd).2]

def weight (d : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => |c| + weight d p / d + 1

theorem weight_bound (p : List ℤ) (d : ℤ) {x : ℝ} (hd : 0 < d) (hx : |x| ≤ 1/(d:ℝ)) :
    |eval p x| ≤ weight d p := by
  induction p with
  | nil => simp [eval,weight]
  | cons a p ih =>
    rw [eval,weight]
    exact step hd hx (by rw [Int.cast_abs]) ih

end Quartic77.Chord.Row
