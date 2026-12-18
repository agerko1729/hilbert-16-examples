import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certifying a polynomial on a short real interval

The integer algorithm computes the coefficients after an affine change
of variable. In the new coordinate, between −1 and 1, the linear term
dominates the constant and all terms of higher degree.
-/

namespace Quartic77.Tangency.IntPoly

def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * eval p x

def slope : List ℤ → ℝ → ℝ
  | [], _ => 0
  | _ :: p, x => eval p x + x * slope p x

theorem derivative (p : List ℤ) (x : ℝ) : HasDerivAt (eval p) (slope p x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons a p ih =>
    simpa only [one_mul, eval, slope] using
      (((hasDerivAt_id' x).mul ih).const_add (a : ℝ))

/-- Form the coefficients of C + (A + BX)p. -/
def linear (A B C : ℤ) : List ℤ → List ℤ
  | [] => [C]
  | a :: p => (C + A*a) :: linear A B (B*a) p

theorem eval_linear (A B C : ℤ) (p : List ℤ) (x : ℝ) :
    eval (linear A B C p) x = C + ((A:ℝ) + B*x) * eval p x := by
  induction p generalizing C with
  | nil => simp [linear, eval]
  | cons a p ih =>
    rw [linear, eval, ih, eval]
    push_cast
    ring

/-- Substitute (A + BX)/100 and multiply by a common denominator. -/
def translate (A B : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => linear A B (a * 100^(p.length+1)) (translate A B p)

theorem eval_translate (A B : ℤ) (p : List ℤ) (x : ℝ) :
    eval (translate A B p) x = 100^p.length * eval p (((A:ℝ) + B*x)/100) := by
  induction p with
  | nil => simp [translate, eval]
  | cons a p ih =>
    rw [translate, eval_linear, ih, eval, List.length_cons]
    push_cast
    rw [pow_succ]
    ring

def mass : List ℤ → ℤ
  | [] => 0
  | a :: p => |a| + mass p

def cost : List ℤ → ℤ
  | [] => 0
  | _ :: p => mass p + cost p

private theorem mul_unit {x : ℝ} (h : |x| ≤ 1) (v : ℝ) : |x*v| ≤ |v| := by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg v)

theorem sizes (p : List ℤ) {x : ℝ} (h : |x| ≤ 1) :
    |eval p x| ≤ (mass p : ℝ) ∧ |slope p x| ≤ (cost p : ℝ) := by
  induction p with
  | nil => simp [eval, mass, slope, cost]
  | cons a p ih =>
    constructor
    · rw [eval, mass, Int.cast_add, Int.cast_abs]
      exact (abs_add_le _ _).trans
        (add_le_add le_rfl ((mul_unit h _).trans ih.1))
    · rw [slope, cost, Int.cast_add]
      exact (abs_add_le _ _).trans
        (add_le_add ih.1 ((mul_unit h _).trans ih.2))

def direction (up : Bool) : ℤ := if up then 1 else -1

def margin (up : Bool) : List ℤ → ℤ
  | a :: b :: p => direction up * b - |a| - 2*mass p - cost p
  | _ => 0

/-- A positive integer margin gives both strict endpoint signs and a
strictly signed derivative throughout the normalized interval. -/
theorem margin_bound (up : Bool) (p : List ℤ) (h : 0 < margin up p) :
    (direction up : ℝ) * eval p (-1) ≤ -(margin up p : ℝ) ∧
    (margin up p : ℝ) ≤ (direction up : ℝ) * eval p 1 ∧
    ∀ x : ℝ, |x| ≤ 1 → (margin up p : ℝ) ≤ (direction up : ℝ) * slope p x := by
  match p with
  | [] => simp [margin] at h
  | [_] => simp [margin] at h
  | a :: b :: p =>
    have hl := sizes p (x := -1) (by norm_num)
    have hr := sizes p (x := 1) (by norm_num)
    have hm : 0 ≤ (mass p : ℝ) := (abs_nonneg _).trans hl.1
    have hc : 0 ≤ (cost p : ℝ) := (abs_nonneg _).trans hl.2
    have ha := le_abs_self (a : ℝ)
    have ha' := neg_le_abs (a : ℝ)
    have ll := abs_le.mp hl.1
    have rr := abs_le.mp hr.1
    refine ⟨?_, ?_, ?_⟩
    · cases up <;> simp [margin, direction, eval] <;>
        linarith only [ha,ha',hc,hm,ll.1,ll.2]
    · cases up <;> simp [margin, direction, eval] <;>
        linarith only [ha,ha',hc,hm,rr.1,rr.2]
    · intro x hx
      have hs := sizes p hx
      have h₁ := abs_le.mp ((mul_unit hx _).trans hs.1)
      have h₂ := abs_le.mp ((mul_unit hx _).trans ((mul_unit hx _).trans hs.2))
      cases up <;> simp [margin, direction, slope, eval] <;>
        linarith only [abs_nonneg (a : ℝ),h₁.1,h₁.2,h₂.1,h₂.2]

end Quartic77.Tangency.IntPoly
