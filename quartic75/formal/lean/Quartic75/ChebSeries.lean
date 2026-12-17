import Quartic75.Cheb

/-!
# From a degree-23 truncation to the Chebyshev windows

The coefficients use the variable z (centered at the midpoint of the test
range). The weighted sum controls both the polynomial and its derivative.
Two uniform errors account for truncating the series and for taking the
actual finite return, respectively.
-/

namespace Quartic75.Cheb

open Finset

def poly (p : Fin 24 → ℝ) (z : ℝ) : ℝ :=
  ∑ j, p j * z ^ j.val

def coeff : Fin 24 → ℝ :=
  ![1,0,-128,0,2688,0,-21504,0,84480,0,-180224,0,212992,0,
    -131072,0,32768,0,0,0,0,0,0,0]

theorem T16_poly : T16 = poly coeff := by
  funext z
  simp [poly, T16, coeff, double, Fin.sum_univ_succ]
  ring

theorem deriv_poly (p : Fin 24 → ℝ) (z : ℝ) :
    HasDerivAt (poly p) (∑ j, p j * (j.val : ℝ) * z ^ (j.val - 1)) z := by
  apply HasDerivAt.fun_sum
  intro j _
  simpa [mul_assoc] using ((hasDerivAt_pow j.val z).const_mul (p j))

/-- Sum of the absolute coefficient errors weighted by one plus the degree. -/
def coeffError (p : Fin 24 → ℝ) : ℝ :=
  ∑ j, (1 + (j.val : ℝ)) * |p j - coeff j|

private theorem sum_bound (p k : Fin 24 → ℝ)
    (hb : ∀ j, |k j| ≤ 1 + (j.val : ℝ)) :
    |(∑ j, p j * k j) - (∑ j, coeff j * k j)| ≤ coeffError p := by
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro j _
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)

theorem poly_error (p : Fin 24 → ℝ) (z : ℝ) (h : |z| ≤ 1) :
    |poly p z - T16 z| ≤ coeffError p ∧
    |deriv (poly p) z - deriv T16 z| ≤ coeffError p := by
  have unit (n : ℕ) : |z ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg z) h
  rw [T16_poly]
  constructor
  · exact sum_bound p (fun j ↦ z ^ j.val) fun j ↦ by linarith [unit j.val]
  · rw [(deriv_poly p z).deriv, (deriv_poly coeff z).deriv]
    simp only [mul_assoc]
    apply sum_bound
    intro j
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (unit _) (Nat.cast_nonneg _)).trans (by linarith)

/-- An analytic or dynamical error bound in normalized coordinates. -/
structure Residual (f g : ℝ → ℝ) : Prop where
  value : ∀ z, |z| ≤ 999 / 1000 → |f z - g z| ≤ 1 / 1000000
  slope : ∀ z, |z| ≤ 999 / 1000 → |deriv f z - deriv g z| ≤ 1 / 1000000

private theorem three_errors {u v w x : ℝ}
    (hu : |u - v| ≤ 1 / 1000000) (hv : |v - w| ≤ 1 / 1000000)
    (hw : |w - x| ≤ 1 / 1000000) : |u - x| ≤ 1 / 200 := by
  rw [abs_le] at hu hv hw ⊢
  constructor <;> linarith

/-- `p` is the normalized degree-23 truncation, `m` is the normalized limiting
test, and `g` is the normalized return displacement. -/
theorem Close.of_coefficients {p : Fin 24 → ℝ} {g m : ℝ → ℝ}
    (hd : ∀ z, |z| ≤ 999 / 1000 → DifferentiableAt ℝ g z)
    (hp : coeffError p ≤ 1 / 1000000)
    (hm : Residual m (poly p)) (hg : Residual g m) : Close g where
  diff := hd
  value z hz := three_errors (hg.value z hz) (hm.value z hz)
    ((poly_error p z (hz.trans (by norm_num))).1.trans hp)
  slope z hz := three_errors (hg.slope z hz) (hm.slope z hz)
    ((poly_error p z (hz.trans (by norm_num))).2.trans hp)

end Quartic75.Cheb
