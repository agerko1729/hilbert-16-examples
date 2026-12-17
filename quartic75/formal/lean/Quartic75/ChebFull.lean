import Quartic75.ChebCauchy
import Quartic75.FieldConstants

/-!
# The full central ovals at the rational parameters

The remaining hypotheses are an enclosure for each transformed
coefficient, a holomorphic remainder with its majorant, regularity of
the return, and the perturbation estimate for the return as a function
of the level offset.
-/

namespace Quartic75.Cheb

open Set

noncomputable section

def ordinary : ℝ := (Data.ordinaryScale : ℝ)
def step : ℝ := (Data.eps : ℝ)
def sigma : ℝ := step * (Data.gamma : ℝ)
def tolerance : ℝ := (Data.tol : ℝ)

theorem ordinary_bounds : 27 / 10^23 < ordinary ∧ ordinary < 28 / 10^23 := by
  unfold ordinary
  have hl : ((27 / 10^23 : ℚ) : ℝ) < Data.ordinaryScale :=
    Rat.cast_lt.mpr Data.ordinary_scale_bounds.1
  have hu : (Data.ordinaryScale : ℝ) < (28 / 10^23 : ℚ) :=
    Rat.cast_lt.mpr Data.ordinary_scale_bounds.2
  push_cast at hl hu
  exact ⟨hl, hu⟩

theorem step_bounds : 0 < step ∧ step ≤ 1 := by
  unfold step
  have h : 0 < Data.eps ∧ Data.eps ≤ 1 := ⟨Data.eps_pos, Data.eps_small.le.trans (by norm_num)⟩
  exact_mod_cast h

theorem sigma_bounds : 0 < sigma ∧ sigma ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, hg, hg', _⟩ := Data.parameters
  have h : (0:ℝ) < Data.gamma ∧ (Data.gamma:ℝ) ≤ 1 := by exact_mod_cast And.intro hg hg'.le
  exact ⟨mul_pos step_bounds.1 h.1, mul_le_one₀ step_bounds.2 h.1.le h.2⟩

theorem tolerance_small : tolerance ≤ normalScale ordinary / 1000000 := by
  have h : Data.tol < (1/10:ℚ)^351 :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by decide)
  have h' : tolerance < (1/10:ℝ)^351 := by
    unfold tolerance
    have hh : (Data.tol : ℝ) < ((1/10:ℚ)^351 : ℚ) := Rat.cast_lt.mpr h
    push_cast at hh
    exact hh
  calc
    _ ≤ (1/10:ℝ)^351 := h'.le
    _ = (1 / 10 ^ 345) / 1000000 := by
      rw [show 351 = 345 + 6 by norm_num, pow_add, one_div_pow]
      norm_num
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (normalScale_lower ordinary_bounds.1).le (by norm_num)

/-- Energy displacement divided by σε, minus the limiting function. -/
def finiteError (c : ℝ) (R M : ℝ → ℝ) (s : ℝ) : ℝ :=
  (R (c + s) - (c + s)) / (sigma * step) - M s

/-- Estimates in the original offset s, before Chebyshev rescaling. -/
structure Perturbation (c : ℝ) (R M : ℝ → ℝ) : Prop where
  diff : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10), DifferentiableAt ℝ (finiteError c R M) s
  value : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10), |finiteError c R M s| ≤ tolerance
  slope : ∀ s ∈ Ioo (1 / 10^50) (1 / 10^10), |deriv (finiteError c R M) s| ≤ tolerance

variable {c : ℝ} {R M : ℝ → ℝ}

private theorem finite_identity :
    normalized c ordinary (displacementScale ordinary sigma step) R =
      fun z ↦ test ordinary M z - finiteError c R M (energy 0 ordinary z) /
        (2 * Real.pi * normalScale ordinary) := by
  have hp := Real.pi_pos
  have hs := sigma_bounds.1
  have ht := step_bounds.1
  have hS : 0 < normalScale ordinary :=
    lt_trans (by positivity) (normalScale_lower ordinary_bounds.1)
  funext z
  unfold normalized test finiteError displacementScale
  rw [show c + energy 0 ordinary z = energy c ordinary z by simp [energy]]
  field_simp
  ring

theorem offset_derivative {z : ℝ} (hz : |z| ≤ 999 / 1000) :
    |2 * ordinary ^ 2 * (1 + z)| ≤ 1 := by
  have ha : 0 < ordinary := by linarith only [ordinary_bounds.1]
  have ha' : ordinary ≤ 1/10 := by linarith only [ordinary_bounds.2]
  have ht : 0 < 1+z := by linarith only [(abs_le.mp hz).1]
  have hu : 1+z ≤ 2 := by linarith only [(abs_le.mp hz).2]
  rw [abs_of_pos (by positivity)]
  calc
    _ ≤ (2:ℝ) * (1/10)^2 * 2 := by gcongr
    _ ≤ _ := by norm_num

theorem Perturbation.comparison (h : Perturbation c R M)
    (hd : ∀ z, |z| ≤ 999 / 1000 → DifferentiableAt ℝ (test ordinary M) z) :
    Residual (normalized c ordinary (displacementScale ordinary sigma step) R)
      (test ordinary M) := by
  have hp : (1:ℝ) < Real.pi := by linarith only [Real.two_le_pi]
  have hS : 0 < normalScale ordinary :=
    lt_trans (by positivity) (normalScale_lower ordinary_bounds.1)
  have scaled (t : ℝ) (ht : |t| ≤ tolerance) :
      |t / (2 * Real.pi * normalScale ordinary)| ≤ 1 / 1000000 := by
    have pos : 0 < 2 * Real.pi * normalScale ordinary := by positivity
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    nlinarith only [ht, hS, tolerance_small, mul_pos hS (sub_pos.mpr hp)]
  have range (z : ℝ) (hz : |z| ≤ 999 / 1000) :
      energy 0 ordinary z ∈ Ioo (1 / 10^50) (1 / 10^10) := by
    simpa only [mem_Ioo, sub_zero] using
      energy_offset (c := 0) ordinary_bounds.1 ordinary_bounds.2 hz
  rw [finite_identity (M := M)]
  constructor
  · intro z hz
    dsimp only
    rw [sub_sub_cancel_left, abs_neg]
    exact scaled _ (h.value _ (range z hz))
  · intro z hz
    have he := ((h.diff _ (range z hz)).hasDerivAt.comp z
      (energy_deriv 0 ordinary z)).div_const (2 * Real.pi * normalScale ordinary)
    have hder := ((hd z hz).hasDerivAt.sub he).deriv
    change deriv (fun z ↦ test ordinary M z - finiteError c R M (energy 0 ordinary z) /
        (2 * Real.pi * normalScale ordinary)) z = _ at hder
    rw [hder, sub_sub_cancel_left, abs_neg]
    apply scaled
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (offset_derivative hz)).trans
      (h.slope _ (range z hz))

/-- All brackets in the F-coordinate at the fixed rational parameter values. -/
theorem fixed_brackets {p : Fin 24 → ℝ} {E : ℂ → ℂ}
    (hd : ∀ z, |z| ≤ 999 / 1000 → DifferentiableAt ℝ R (energy c ordinary z))
    (hp : ∀ j, |p j - coeff j| ≤ 1 / 10 ^ 9)
    (hm : Tail ordinary M p E) (hr : Perturbation c R M) :
    Brackets c ordinary R := by
  obtain ⟨hdm, ht⟩ := hm.comparison ordinary_bounds.1 ordinary_bounds.2
  exact brackets_of_coefficients (by linarith only [ordinary_bounds.1])
    (by linarith only [ordinary_bounds.2])
    sigma_bounds.1 sigma_bounds.2 step_bounds.1 step_bounds.2
    hd (coefficient_check hp) ht (hr.comparison hdm)

end
end Quartic75.Cheb
