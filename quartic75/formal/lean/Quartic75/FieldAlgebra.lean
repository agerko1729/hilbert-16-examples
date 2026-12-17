import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Elementary facts about homogeneous forms

The three letters stand for the homogeneous variables X, L and Z.
Dehomogenizing at L = 1 gives a polynomial on the physical plane.
The grading records both an upper bound on the degree and the exponent
for extracting the coefficient of the highest pure power of X.
-/
namespace Quartic75
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 2) ℚ

/-- A grammar for homogeneous arithmetic expressions with rational coefficients. -/
inductive Form : ℕ → Type
  | x : Form 1
  | l : Form 1
  | z : Form 1
  | scale {n} : ℚ → Form n → Form n
  | add {n} : Form n → Form n → Form n
  | mul {n m} : Form n → Form m → Form (n+m)

namespace Form
variable {n m : ℕ}
noncomputable section

/-- Polynomial on the physical plane after setting L = 1. -/
def poly {n : ℕ} : Form n → Poly
  | .x => X 0
  | .l => 1
  | .z => X 1
  | .scale k a => C k * poly a
  | .add a b => poly a + poly b
  | .mul a b => poly a * poly b

/-- Homogeneous evaluation. -/
def value {n : ℕ} (x l z : ℝ) : Form n → ℝ
  | .x => x
  | .l => l
  | .z => z
  | .scale k a => k * value x l z a
  | .add a b => value x l z a + value x l z b
  | .mul a b => value x l z a * value x l z b

/-- Majorant for the coefficient one-norm, before and after dehomogenization. -/
def size {n : ℕ} : Form n → ℚ
  | .x | .l | .z => 1
  | .scale k a => |k| * size a
  | .add a b => size a + size b
  | .mul a b => size a * size b

/-- Evaluation on the homogeneous X-axis in rational arithmetic. -/
def lead {n : ℕ} : Form n → ℚ
  | .x => 1
  | .l | .z => 0
  | .scale k a => k * lead a
  | .add a b => lead a + lead b
  | .mul a b => lead a * lead b

theorem degree (a : Form n) : a.poly.totalDegree ≤ n := by
  induction a with
  | x | l | z => simp [poly]
  | scale k a ih =>
    exact (totalDegree_mul _ _).trans (by simpa using ih)
  | add a b ih jh => exact (totalDegree_add _ _).trans (max_le ih jh)
  | mul a b ih jh => exact (totalDegree_mul _ _).trans (add_le_add ih jh)

theorem eval (a : Form n) (x z : ℝ) :
    eval₂ (Rat.castHom ℝ) ![x,z] a.poly = a.value x 1 z := by
  induction a <;> simp [poly, value, *]

theorem homogeneous (a : Form n) (x l z t : ℝ) :
    a.value (t*x) (t*l) (t*z) = t^n * a.value x l z := by
  induction a <;> simp only [value, *, pow_add, pow_one] <;> ring

theorem size_nonneg (a : Form n) : 0 ≤ a.size := by
  induction a with
  | x | l | z => exact zero_le_one
  | scale k a ih => exact mul_nonneg (abs_nonneg _) ih
  | add a b ih jh => exact add_nonneg ih jh
  | mul a b ih jh => exact mul_nonneg ih jh

private theorem mult_bound (a : Form n) (p : Poly) (B : ℚ) (hB : 0 ≤ B)
    (h : ∀ d, |p.coeff d| ≤ B) (d) : |(a.poly * p).coeff d| ≤ a.size * B := by
  induction a generalizing p B d with
  | x | z =>
    simp only [poly, size, one_mul, coeff_X_mul']
    split
    · exact h _
    · simpa using hB
  | l => simpa [poly, size] using h d
  | scale k a ih =>
    simp only [poly, size, mul_assoc, coeff_C_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (ih p B hB h d) (abs_nonneg k)
  | add a b ih jh =>
    simp only [poly, size, add_mul, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (ih p B hB h d) (jh p B hB h d))
  | mul a b ih jh =>
    simp only [poly, size, mul_assoc]
    exact ih _ _ (mul_nonneg b.size_nonneg hB) (jh p B hB h) d

theorem coeff_bound (a : Form n) (d) : |a.poly.coeff d| ≤ a.size := by
  have h : ∀ j, |(1 : Poly).coeff j| ≤ 1 := by
    intro j
    rw [coeff_one]
    split <;> simp
  simpa using mult_bound a 1 1 zero_le_one h d

private theorem coeff_le_degree (p : Poly) {i : ℕ}
    (h : p.coeff (Finsupp.single 0 i) ≠ 0) : i ≤ p.totalDegree := by
  simpa using le_totalDegree (mem_support_iff.mpr h)

private theorem top_mul (p q : Poly) (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ m) :
    (p*q).coeff (Finsupp.single 0 (n+m)) =
      p.coeff (Finsupp.single 0 n) * q.coeff (Finsupp.single 0 m) := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  change (∑ t ∈ Finset.antidiagonal (n+m),
    p.coeff (Finsupp.single 0 t.1) * q.coeff (Finsupp.single 0 t.2)) = _
  refine Finset.sum_eq_single (n,m) ?_ ?_
  · rintro ⟨s,t⟩ hst hne
    have hs : s+t = n+m := Finset.mem_antidiagonal.mp hst
    by_cases h₁ : p.coeff (Finsupp.single 0 s) = 0
    · simp [h₁]
    by_cases h₂ : q.coeff (Finsupp.single 0 t) = 0
    · simp [h₂]
    have := (coeff_le_degree p h₁).trans hp
    have := (coeff_le_degree q h₂).trans hq
    exact (hne (Prod.ext (by omega) (by omega))).elim
  · simp

theorem coeff_lead (a : Form n) : a.poly.coeff (Finsupp.single 0 n) = a.lead := by
  induction a with
  | x | l | z => simp [poly, lead, coeff_one, eq_comm]
  | scale k a ih => rw [poly, lead, coeff_C_mul, ih]
  | add a b ih jh => rw [poly, lead, coeff_add, ih, jh]
  | mul a b ih jh => rw [poly, lead, top_mul _ _ a.degree b.degree, ih, jh]

theorem exact_degree (a : Form n) (h : a.lead ≠ 0) : a.poly.totalDegree = n :=
  le_antisymm a.degree (coeff_le_degree _ (a.coeff_lead.trans_ne h))

end
end Form
end Quartic75
