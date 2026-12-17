import Quartic77.Model.Row
import Quartic77.Model.Periods
import Mathlib.Analysis.Calculus.MeanValue

/-! # Rational polynomial dilation and uniform size checks -/
namespace Quartic77.Chord
open Tangency.IntPoly Set

def Row.squeeze (a b k : ℤ) : List ℤ → List ℤ
  | [] => []
  | h :: l => k*h*b^(l.length+1) :: Row.squeeze a b (a*k) l

theorem Row.eval_squeeze (a b k : ℤ) (p : List ℤ) (x : ℝ) (hb : b ≠ 0) :
    eval (Row.squeeze a b k p) x = (k:ℝ)*(b:ℝ)^p.length * eval p ((a:ℝ)/b*x) := by
  have hn : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  induction p generalizing k with
  | nil => simp [Row.squeeze,eval]
  | cons h l ih =>
    rw [Row.squeeze,eval,eval,ih,List.length_cons,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_pow]
    rw [pow_succ]
    field_simp

theorem Row.shift (n : ℕ) (p : List ℤ) (x : ℝ) :
    eval (List.replicate n 0 ++ p) x = x^n * eval p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,eval,Int.cast_zero,zero_add,ih,pow_succ]
    ring

structure Table where
  row : List ℤ
  den : ℤ

namespace Table

noncomputable def val (t : Table) (x : ℝ) := eval t.row x/(t.den:ℝ)

def zoom (t : Table) (a b : ℤ) : Table :=
  ⟨Row.squeeze a b 1 t.row, t.den*b^t.row.length⟩

def mulX (t : Table) (a b : ℤ) : Table := ⟨0 :: Row.scale a t.row, t.den*b⟩

def sub (s t : Table) : Table :=
  ⟨Row.plus (Row.scale t.den s.row) (Row.scale (-s.den) t.row),s.den*t.den⟩

variable (s t : Table) (a b : ℤ)

theorem zoom_pos (h : 0 < t.den) (hp : 0 < b) : 0 < (t.zoom a b).den := by
  change 0 < t.den*b^t.row.length
  positivity

theorem mulX_pos (h : 0 < t.den) (hp : 0 < b) : 0 < (t.mulX a b).den :=
  mul_pos h hp

theorem sub_pos (hs : 0 < s.den) (ht : 0 < t.den) : 0 < (s.sub t).den := mul_pos hs ht

theorem zoom_val (x : ℝ) (hb : 0 < b) :
    (t.zoom a b).val x = t.val ((a:ℝ)/b*x) := by
  have hn : (b:ℝ)^t.row.length ≠ 0 := by positivity
  unfold val zoom
  rw [Row.eval_squeeze _ _ _ _ _ hb.ne',Int.cast_one,one_mul,Int.cast_mul,Int.cast_pow]
  rw [mul_comm ((b:ℝ)^t.row.length),mul_div_mul_right _ _ hn]

theorem mulX_val (x : ℝ) :
    (t.mulX a b).val x = (a:ℝ)/b*x*t.val x := by
  unfold val mulX
  rw [eval,Row.scale_eval,Int.cast_zero,zero_add,Int.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem sub_val (x : ℝ) (hs : 0 < s.den) (ht : 0 < t.den) :
    (s.sub t).val x = s.val x - t.val x := by
  have h₁ : (s.den:ℝ) ≠ 0 := by positivity
  have h₂ : (t.den:ℝ) ≠ 0 := by positivity
  unfold val sub
  rw [Row.plus_eval,Row.scale_eval,Row.scale_eval,Int.cast_neg,Int.cast_mul]
  field_simp
  ring

theorem bound (ht : 0 < t.den) (hb : 0 < b) (hc : mass t.row*b ≤ a*t.den)
    {x : ℝ} (hx : |x| ≤ 1) : |t.val x| ≤ (a:ℝ)/b := by
  have hp : (0:ℝ) < t.den := by exact_mod_cast ht
  have hq : (0:ℝ) < b := by exact_mod_cast hb
  have hr : (mass t.row:ℝ)*b ≤ (a:ℝ)*t.den := by exact_mod_cast hc
  rw [val,abs_div,abs_of_pos hp,div_le_div_iff₀ hp hq]
  exact (mul_le_mul_of_nonneg_right (sizes t.row hx).1 hq.le).trans hr

theorem lipschitz (ht : 0 < t.den) (hc : cost t.row ≤ a*t.den)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |t.val x - t.val y| ≤ (a:ℝ)*|x-y| := by
  have hp : (0:ℝ) < t.den := by exact_mod_cast ht
  have hr : (cost t.row:ℝ) ≤ (a:ℝ)*t.den := by exact_mod_cast hc
  have hd (v : ℝ) (_ : v ∈ Icc (-1:ℝ) 1) :
      HasDerivWithinAt t.val (slope t.row v/(t.den:ℝ)) (Icc (-1:ℝ) 1) v :=
    ((derivative t.row v).div_const _).hasDerivWithinAt
  have he (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) : ‖slope t.row v/(t.den:ℝ)‖ ≤ (a:ℝ) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (sizes t.row (abs_le.mpr hv)).2.trans hr
  exact (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (abs_le.mp hy) (abs_le.mp hx)

end Table
end Quartic77.Chord
