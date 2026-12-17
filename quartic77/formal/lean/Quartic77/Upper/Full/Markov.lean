import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! A derivative bound on the closed interval using the longer of the two
subintervals ending at the evaluation point. -/

namespace Quartic77.PolyBound
open Polynomial Polynomial.Chebyshev Set
noncomputable section
set_option autoImplicit false

private theorem at_one {p : Polynomial ℝ} {n : ℕ} (hd : p.natDegree ≤ n)
    (hb : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ 1) :
    |p.derivative.eval 1| ≤ (n : ℝ)^2 := by
  have step (q : Polynomial ℝ) (hq : q.natDegree ≤ n)
      (h : ∀ x : ℝ, |x| ≤ 1 → |q.eval x| ≤ 1) : q.derivative.eval 1 ≤ (n : ℝ)^2 := by
    have ht := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1)
      le_rfl (degree_le_of_natDegree_le hq) (fun x hx => h x (abs_le.mpr hx))
    simpa only [Function.iterate_one, derivative_T_eval_one, Int.cast_natCast] using ht
  have hw := step (-p) (by simpa using hd) (by simpa using hb)
  rw [derivative_neg, eval_neg] at hw
  exact abs_le.mpr ⟨by linarith only [hw], step p hd hb⟩

def affine (a b : ℝ) : Polynomial ℝ := C a + C b * X

@[simp] theorem affine_eval (a b x : ℝ) : (affine a b).eval x = a+b*x := by
  simp [affine]

theorem affine_degree (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (affine a b)).natDegree ≤ p.natDegree := by
  have h : (affine a b).natDegree ≤ 1 := by
    unfold affine
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree h)

private theorem markov_pos {p : Polynomial ℝ} {n : ℕ} {B x : ℝ} (hd : p.natDegree ≤ n)
    (hB : 0 < B) (hb : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ B) (hx : |x| ≤ 1) :
    |p.derivative.eval x| ≤ 2*(n : ℝ)^2*B := by
  obtain ⟨a,b,he,hl,hu⟩ : ∃ a b : ℝ, a+b=x ∧ 1/2 ≤ |b| ∧ |a|+|b| ≤ 1 := by
    rcases abs_le.mp hx with ⟨hx₁,hx₂⟩
    rcases le_total 0 x with hh|hh
    · refine ⟨(x-1)/2, (x+1)/2, by ring, ?_⟩
      rw [abs_of_nonpos (show (x-1)/2 ≤ 0 by linarith),
        abs_of_nonneg (show 0 ≤ (x+1)/2 by linarith)]
      constructor <;> linarith
    · refine ⟨(x+1)/2, (x-1)/2, by ring, ?_⟩
      rw [abs_of_nonneg (show 0 ≤ (x+1)/2 by linarith),
        abs_of_nonpos (show (x-1)/2 ≤ 0 by linarith)]
      constructor <;> linarith
  let q := C B⁻¹ * p.comp (affine a b)
  have hq : q.natDegree ≤ n := by
    refine natDegree_mul_le.trans ?_
    simpa using (affine_degree p a b).trans hd
  have hqb (t : ℝ) (ht : |t| ≤ 1) : |q.eval t| ≤ 1 := by
    have harg : |a+b*t| ≤ 1 := calc
      _ ≤ |a|+|b*t| := abs_add_le _ _
      _ ≤ |a|+|b| := by rw [abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) ht
      _ ≤ 1 := hu
    simp only [q, eval_mul, eval_C, eval_comp, affine_eval, abs_mul, abs_inv, abs_of_pos hB]
    exact (inv_mul_le_iff₀ hB).2 (by simpa using hb _ harg)
  have hdq : q.derivative.eval 1 = B⁻¹*(p.derivative.eval x * b) := by
    simp [q, derivative_comp, eval_comp, affine, he, mul_comm b]
  have ht := at_one hq hqb
  rw [hdq, abs_mul, abs_mul, abs_inv, abs_of_pos hB, inv_mul_le_iff₀ hB] at ht
  nlinarith only [ht, mul_le_mul_of_nonneg_left hl (abs_nonneg (p.derivative.eval x))]

theorem markov {p : Polynomial ℝ} {n : ℕ} {B x : ℝ} (hd : p.natDegree ≤ n)
    (hb : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ B) (hx : |x| ≤ 1) :
    |p.derivative.eval x| ≤ 2*(n : ℝ)^2*B := by
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb x hx)
  refine le_of_forall_pos_le_add fun ε he => ?_
  have h := markov_pos hd (show 0 < B+ε/(1+2*(n:ℝ)^2) by positivity)
    (fun y hy => (hb y hy).trans (le_add_of_nonneg_right (by positivity))) hx
  refine h.trans ?_
  rw [mul_add, ← mul_div_assoc]
  apply add_le_add_right
  apply (div_le_iff₀ (by positivity)).2
  linarith

theorem variation {p : Polynomial ℝ} {n : ℕ} {B x y : ℝ} (hd : p.natDegree ≤ n)
    (hb : ∀ x : ℝ, |x| ≤ 1 → |p.eval x| ≤ B) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |p.eval x - p.eval y| ≤ 2*(n : ℝ)^2*B * |x-y| := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (p.hasDerivAt z).differentiableAt) _ (convex_Icc (-1 : ℝ) 1)
    (abs_le.mp hy) (abs_le.mp hx)
  intro z hz
  rw [(p.hasDerivAt z).deriv, Real.norm_eq_abs]
  exact markov hd hb (abs_le.mpr hz)

end
end Quartic77.PolyBound
