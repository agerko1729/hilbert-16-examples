import Quartic75.ChebReturn
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Normalization and the discarded analytic tail

A bound on the complex disc |z| < 2 controls both the value and
the derivative on |z| ≤ 999/1000. This uses Cauchy's estimate on a
unit disc about each real argument.
-/

namespace Quartic75.Cheb

open Set Metric Filter
open scoped Topology

variable {a : ℝ} {M : ℝ → ℝ} {p : Fin 24 → ℝ} {E : ℂ → ℂ}

theorem coefficient_check (hp : ∀ j, |p j - coeff j| ≤ 1 / 10 ^ 9) :
    coeffError p ≤ 1 / 1000000 := by
  unfold coeffError
  calc
    _ ≤ ∑ j : Fin 24, (1 + (j.val : ℝ)) * (1 / 10 ^ 9) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hp j) (by positivity)
    _ = 300 / 10 ^ 9 := by norm_num [Fin.sum_univ_succ]
    _ ≤ _ := by norm_num

private theorem ten345 : (10 : ℝ)^345 = (10^115)^3 := by rw [← pow_mul]

theorem normalScale_lower (ha : 27 / 10 ^ 23 < a) :
    1 / 10 ^ 345 < normalScale a := by
  unfold normalScale
  calc
    _ < (69000:ℝ) * (27 / 10 ^ 23)^16 / 32768 := by rw [ten345]; norm_num
    _ ≤ _ := by
      gcongr
      norm_num

/-- Unnormalized majorant for the tail of M/(2π), evaluated at w = 3a. -/
noncomputable def tailBound (a : ℝ) : ℝ :=
  2 * 10 ^ 32 * (200000 * (3 * a) ^ 2) ^ 12 +
    100 * (3 * a / (3/1000)) ^ 27 / (3 * a) ^ 2

theorem tail_check (ha : 27 / 10 ^ 23 < a) (ha' : a < 28 / 10 ^ 23) :
    tailBound a ≤ normalScale a / 1000000 := by
  have ha₀ : 0 < a := by linarith
  unfold tailBound
  calc
    _ ≤ 2 * (10:ℝ)^32 * (200000 * (3 * (28 / 10 ^ 23))^2)^12 +
        100 * (3 * (28 / 10 ^ 23) / (3/1000))^27 / (3 * (27 / 10 ^ 23))^2 := by
      gcongr
    _ ≤ (1 / 10 ^ 345) / 1000000 := by rw [ten345]; norm_num
    _ ≤ _ := by gcongr; exact (normalScale_lower ha).le

noncomputable def test (a : ℝ) (M : ℝ → ℝ) (z : ℝ) : ℝ :=
  -M (energy 0 a z) / (2 * Real.pi * normalScale a)

/-- Analytic inputs concerning the tail of the limiting test. -/
structure Tail (a : ℝ) (M : ℝ → ℝ) (p : Fin 24 → ℝ) (E : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ E (ball 0 2)
  bound : ∀ w ∈ ball 0 2, ‖E w‖ ≤ tailBound a
  expansion : ∀ z : ℝ, |z| < 1 →
    M (energy 0 a z) / (2 * Real.pi) = -normalScale a * poly p z + (E z).re

theorem Tail.cauchy (h : Tail a M p E) {z : ℝ} (hz : |z| < 1) :
    |(E z).re| ≤ tailBound a ∧
    |(deriv E (z:ℂ)).re| ≤ tailBound a ∧
    HasDerivAt (fun x : ℝ ↦ (E x).re) (deriv E (z:ℂ)).re z := by
  have sub : closedBall (z:ℂ) 1 ⊆ ball 0 2 := by
    intro w hw
    rw [mem_ball]
    have hz' : dist (z:ℂ) 0 < 1 := by simpa using hz
    linarith only [dist_triangle w (z:ℂ) 0, mem_closedBall.mp hw, hz']
  have hz' := sub (mem_closedBall_self (show 0 ≤ (1:ℝ) by norm_num))
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < (1:ℝ) by norm_num) (h.diff.diffContOnCl_ball sub)
    (fun w hw ↦ h.bound w (sub (sphere_subset_closedBall hw)))
  rw [div_one] at hd
  exact ⟨(Complex.abs_re_le_norm _).trans (h.bound _ hz'),
    (Complex.abs_re_le_norm _).trans hd,
    (h.diff.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt.real_of_complex⟩

theorem Tail.comparison (h : Tail a M p E) (ha : 27 / 10 ^ 23 < a)
    (ha' : a < 28 / 10 ^ 23) :
    (∀ z, |z| ≤ 999 / 1000 → DifferentiableAt ℝ (test a M) z) ∧
    Residual (test a M) (poly p) := by
  have hs : 0 < normalScale a := lt_trans (by positivity) (normalScale_lower ha)
  have scaled (t : ℝ) (ht : |t| ≤ tailBound a) : |t / normalScale a| ≤ 1 / 1000000 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith only [ht, tail_check ha ha']
  have rep (z : ℝ) (hz : |z| < 1) : test a M z = poly p z - (E z).re / normalScale a := by
    rw [test, neg_div, ← div_div, h.expansion z hz]
    field_simp
    ring
  have deriv_test (z : ℝ) (hz : |z| < 1) :
      HasDerivAt (test a M)
        (deriv (poly p) z - (deriv E (z : ℂ)).re / normalScale a) z := by
    apply ((deriv_poly p z).differentiableAt.hasDerivAt.sub
      ((h.cauchy hz).2.2.div_const (normalScale a))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show z ∈ Ioo (-1) 1 from abs_lt.mp hz)]
      with y hy
    exact rep y (abs_lt.mpr hy)
  refine ⟨fun z hz ↦ (deriv_test z (by linarith)).differentiableAt, ?_, ?_⟩
  · intro z hz
    have hz' : |z| < 1 := by linarith
    rw [rep z hz', sub_sub_cancel_left, abs_neg]
    exact scaled _ (h.cauchy hz').1
  · intro z hz
    have hz' : |z| < 1 := by linarith
    rw [(deriv_test z hz').deriv, sub_sub_cancel_left, abs_neg]
    exact scaled _ (h.cauchy hz').2.1

end Quartic75.Cheb
