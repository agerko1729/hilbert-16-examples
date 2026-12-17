import Quartic77.Model.Brackets
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The three tangency polynomials

The lengths and all coefficient identities, including the integration
of the odd terms, are checked by kernel reduction. The ordinary test
is also identified with its product of twenty linear factors.
-/

namespace Quartic77.Tangency
open IntPoly

def products : ℕ → List ℤ
  | 0 => [1]
  | n+1 => linear (-(n+1)) 1 0 (products n)

theorem products_eval (n : ℕ) (x : ℝ) :
    eval (products n) (21*x) =
      21^n * ∏ i ∈ Finset.range n, (x - ((i:ℝ)+1)/21) := by
  induction n with
  | zero => simp [products, eval]
  | succ n ih =>
    rw [products, eval_linear, ih, Finset.prod_range_succ, pow_succ]
    push_cast
    ring

def coefficient : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k+1 => coefficient p k

theorem expansion (p : List ℤ) (x : ℝ) :
    eval p x = ∑ i ∈ Finset.range p.length, (coefficient p i : ℝ)*x^i := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rw [eval, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [coefficient, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def pNum : List ℤ := products 20
def pDen : ℤ := 21^20
def hDen : ℤ := 14549535 * 21^22

/-- Multiply by the common denominator for the odd powers 3 through 21. -/
def hTerm (j : ℕ) : ℤ :=
  4 * (-1)^(j+1) * coefficient pNum (2*j+1) * (14549535 / (2*j+3))

def hTail : ℕ → ℕ → List ℤ
  | _, 0 => []
  | j, n+1 => hTerm j :: 0 :: hTail (j+1) n

def hNum : List ℤ := 0 :: 0 :: 0 :: hTail 0 10

noncomputable def ordinary (D : ℝ) := period pNum pDen D
noncomputable def inner (D : ℝ) := period hNum hDen D
noncomputable def outer (D C x : ℝ) := x^21 * (-40*D/21 + C*x^2)

theorem ordinary_product (D x : ℝ) :
    ordinary D x = D * ∏ i ∈ Finset.range 20, (x - ((i:ℝ)+1)/21) := by
  unfold ordinary period pNum pDen
  rw [products_eval]
  push_cast
  ring

noncomputable def Pj (j : ℕ) : ℝ := (coefficient pNum j : ℝ)*21^j / 21^20

theorem ordinary_series (D x : ℝ) :
    ordinary D x = D * ∑ j ∈ Finset.range 21, Pj j * x^j := by
  unfold ordinary period
  rw [expansion, show pNum.length = 21 from by decide +kernel]
  rw [mul_div_assoc, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Pj, mul_pow, pDen, Int.cast_pow, Int.cast_ofNat]
  ring

private theorem hTail_eval (n j : ℕ) (x : ℝ) :
    eval (hTail j n) x =
      ∑ i ∈ Finset.range n, (hTerm (j+i):ℝ) * x^(2*i) := by
  induction n generalizing j with
  | zero => simp [hTail, eval]
  | succ n ih =>
    rw [hTail, eval, eval, ih, Finset.sum_range_succ']
    simp only [Int.cast_zero, zero_add, add_zero, mul_zero, pow_zero, mul_one]
    rw [add_comm, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show j+1+i = j+(i+1) by omega, Nat.mul_add, mul_one, pow_add]
    ring

private theorem hTerm_id : ∀ j : Fin 10,
    (2*(j.val:ℤ)+3)*hTerm j.val =
      14549535 * (4 * (-1)^(j.val+1) * coefficient pNum (2*j.val+1)) := by
  decide +kernel

/-- Here j starts at zero, so j+1 is the cap index in the paper. -/
theorem inner_series (D x : ℝ) :
    inner D x = D * ∑ j ∈ Finset.range 10,
      4 * (-1:ℝ)^(j+1) * Pj (2*j+1) * x^(2*j+3) / (2*(j:ℝ)+3) := by
  unfold inner period
  have he : eval hNum (21*x) =
      (21*x)^3 * ∑ j ∈ Finset.range 10, (hTerm j:ℝ)*(21*x)^(2*j) := by
    rw [hNum, eval, eval, eval, hTail_eval]
    simp only [Int.cast_zero, zero_add]
    ring
  rw [he, mul_div_assoc, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hn := hTerm_id ⟨j,Finset.mem_range.mp hj⟩
  have hr : (2*(j:ℝ)+3)*(hTerm j:ℝ) =
      14549535 * (4 * (-1:ℝ)^(j+1) * (coefficient pNum (2*j+1):ℝ)) := by
    exact_mod_cast hn
  have hp : 0 < 2*(j:ℝ)+3 := by positivity
  have hz : (hTerm j : ℝ) =
      14549535 * (4 * (-1:ℝ)^(j+1) * (coefficient pNum (2*j+1):ℝ)) / (2*(j:ℝ)+3) :=
    (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact hr)
  rw [hz, Pj, hDen]
  push_cast
  ring

theorem outer_deriv (D C x : ℝ) :
    HasDerivAt (outer D C) (x^20 * (23*C*x^2-40*D)) x := by
  convert (hasDerivAt_pow 21 x).mul (((hasDerivAt_pow 2 x).const_mul C).const_add (-40*D/21)) using 1
  norm_num
  ring

end Quartic77.Tangency
