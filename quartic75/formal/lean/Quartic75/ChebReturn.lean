import Quartic75.ChebSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# From the Chebyshev test to the return in energy coordinates

The energy at the section mark is F = c + a²(1 + z)². For the fixed
quartic, c is the tangency level, a is the ordinary scale and
b = 2πσε S. The test has sign opposite to the energy displacement.
This module assumes differentiability of the return and quantitative
enclosures. It proves ordered sign changes and bounds on the multiplier.
-/

namespace Quartic75.Cheb

open Set

noncomputable def normalScale (a : ℝ) : ℝ :=
  69925.17016450179702994941171469148800 * a ^ 16 / 32768

noncomputable def displacementScale (a σ ε : ℝ) : ℝ :=
  2 * Real.pi * σ * ε * normalScale a

variable {c a b σ ε : ℝ} {R : ℝ → ℝ}

theorem displacementScale_small (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hs : 0 < σ) (hs' : σ ≤ 1) (ht : 0 < ε) (ht' : ε ≤ 1) :
    0 < displacementScale a σ ε ∧ displacementScale a σ ε ≤ a ^ 2 / 1000000 := by
  unfold displacementScale normalScale
  have hp := Real.pi_pos
  have hp' := Real.pi_le_four
  refine ⟨by positivity, ?_⟩
  rw [show a ^ 16 = a ^ 2 * a ^ 14 by ring]
  calc
    _ ≤ 2 * 4 * 1 * 1 * (70000 * (a ^ 2 * (1 / 10) ^ 14) / 32768) := by
      gcongr
      norm_num
    _ ≤ _ := by nlinarith [sq_nonneg a]

def energy (c a z : ℝ) : ℝ := c + a ^ 2 * (1 + z) ^ 2

theorem energy_deriv (c a z : ℝ) : HasDerivAt (energy c a) (2 * a ^ 2 * (1 + z)) z := by
  convert ((((hasDerivAt_id z).const_add 1).pow 2).const_mul (a ^ 2)).const_add c using 1
  simp only [id_eq]
  ring

theorem energy_lt (ha : 0 < a) {x y : ℝ} (hx : -1 < x) (h : x < y) :
    energy c a x < energy c a y := by
  unfold energy
  gcongr
  linarith

theorem energy_window (ha : 0 < a) (i : Fin 16) :
    energy c a (left i) < energy c a (right i) :=
  energy_lt ha (by linarith [(window i).1]) (window i).2.1

theorem energy_separated (ha : 0 < a) {i j : Fin 16} (hij : i < j) :
    energy c a (right i) < energy c a (left j) :=
  energy_lt ha (by linarith [(window i).1,(window i).2.1]) (separated hij)

theorem energy_offset (hl : 27 / 10 ^ 23 < a) (hu : a < 28 / 10 ^ 23)
    {z : ℝ} (hz : |z| ≤ 999 / 1000) :
    1 / 10 ^ 50 < energy c a z - c ∧ energy c a z - c < 1 / 10 ^ 10 := by
  have hx : 1 / 1000 ≤ 1 + z := by linarith [(abs_le.mp hz).1]
  have hy : 1 + z ≤ 2 := by linarith [(abs_le.mp hz).2]
  have ha : 0 < a := by linarith
  have hp : 0 < 1 + z := by linarith
  unfold energy
  rw [add_sub_cancel_left]
  constructor
  · calc
      _ < (27 / 10 ^ 23 : ℝ)^2 * (1 / 1000)^2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (28 / 10 ^ 23 : ℝ)^2 * 2^2 := by gcongr
      _ < _ := by norm_num

noncomputable def normalized (c a b : ℝ) (R : ℝ → ℝ) (z : ℝ) : ℝ :=
  (energy c a z - R (energy c a z)) / b

theorem normalized_deriv {z : ℝ} (hd : DifferentiableAt ℝ R (energy c a z)) :
    HasDerivAt (normalized c a b R)
      (2 * a ^ 2 * (1 + z) * (1 - deriv R (energy c a z)) / b) z := by
  have h := energy_deriv c a z
  convert (h.sub (hd.hasDerivAt.comp z h)).div_const b using 1
  ring

private theorem T16_slope_upper {z : ℝ} (hz : |z| ≤ 999 / 1000) :
    |deriv T16 z| ≤ 400 := by
  have h : (19 : ℝ) / 10000 ≤ 1 - z ^ 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    nlinarith
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (deriv T16 z))
  rw [T16_energy z] at h'
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (T16 z)], by nlinarith [sq_nonneg (T16 z)]⟩

theorem Close.multiplier (h : Close (normalized c a b R))
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ a ^ 2 / 1000000)
    {i : Fin 16} {z : ℝ} (hz : z ∈ Icc (left i) (right i))
    (hd : DifferentiableAt ℝ R (energy c a z)) :
    0 < deriv R (energy c a z) ∧ deriv R (energy c a z) ≠ 1 := by
  have he := (normalized_deriv (b := b) hd).deriv
  have lower := h.simple hz
  have range := in_domain hz
  have upper : deriv (normalized c a b R) z < 401 := by
    linarith only [(abs_le.mp (T16_slope_upper range)).2,
      (abs_le.mp (h.slope z range)).2]
  constructor
  · by_contra! hle
    have hz' : 1 / 1000 ≤ 1 + z := by linarith only [(abs_le.mp range).1]
    have limit : 401 * b < 2 * a ^ 2 * (1 + z) * (1 - deriv R (energy c a z)) := by
      calc
        _ < 2 * a ^ 2 * (1/1000) * 1 := by nlinarith only [hb', hb]
        _ ≤ _ := by
          have hp : 0 ≤ 1 + z := by linarith
          gcongr
          linarith
    rw [he, div_lt_iff₀ hb] at upper
    exact limit.not_gt upper
  · intro hu
    rw [he, hu, sub_self, mul_zero, zero_div, abs_zero] at lower
    linarith only [lower]

theorem Close.displacement (h : Close (normalized c a b R)) (hb : 0 < b) (i : Fin 16) :
    (R (energy c a (left i)) - energy c a (left i)) *
      (R (energy c a (right i)) - energy c a (right i)) < 0 := by
  have hs := h.opposite i
  unfold normalized at hs
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hb hb), zero_mul] at hs
  convert hs using 1
  ring

/-- Properties in the original return coordinate. -/
structure Brackets (c a : ℝ) (R : ℝ → ℝ) : Prop where
  ordered : ∀ i, energy c a (left i) < energy c a (right i)
  separated : ∀ i j, i < j → energy c a (right i) < energy c a (left j)
  signs : ∀ i, (R (energy c a (left i)) - energy c a (left i)) *
    (R (energy c a (right i)) - energy c a (right i)) < 0
  multiplier : ∀ i x, x ∈ Icc (energy c a (left i)) (energy c a (right i)) →
    DifferentiableAt ℝ R x ∧ 0 < deriv R x ∧ deriv R x ≠ 1

theorem Brackets.continuous (h : Brackets c a R) (i : Fin 16) :
    ContinuousOn (fun x ↦ R x - x) (Icc (energy c a (left i)) (energy c a (right i))) :=
  fun x hx ↦ ((h.multiplier i x hx).1.continuousAt.sub continuousAt_id).continuousWithinAt

theorem Close.brackets (h : Close (normalized c a b R))
    (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ a ^ 2 / 1000000)
    (hd : ∀ z, |z| ≤ 999 / 1000 → DifferentiableAt ℝ R (energy c a z)) :
    Brackets c a R where
  ordered := energy_window ha
  separated _ _ := energy_separated ha
  signs := h.displacement hb
  multiplier i x hx := by
    have hc : ContinuousOn (energy c a) (Icc (left i) (right i)) :=
      fun z _ ↦ (energy_deriv c a z).continuousAt.continuousWithinAt
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (window i).2.1.le hc hx
    have hdiff := hd z (in_domain hz)
    exact ⟨hdiff, h.multiplier ha hb hb' hz hdiff⟩

/-- Coefficient, tail and finite-perturbation enclosures suffice for
sixteen disjoint brackets with positive, nonunit return derivative. -/
theorem brackets_of_coefficients {p : Fin 24 → ℝ} {m : ℝ → ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 10)
    (hs : 0 < σ) (hs' : σ ≤ 1) (ht : 0 < ε) (ht' : ε ≤ 1)
    (hd : ∀ z, |z| ≤ 999 / 1000 → DifferentiableAt ℝ R (energy c a z))
    (hp : coeffError p ≤ 1 / 1000000) (hm : Residual m (poly p))
    (hg : Residual (normalized c a (displacementScale a σ ε) R) m) :
    Brackets c a R := by
  obtain ⟨hb, hb'⟩ := displacementScale_small ha ha' hs hs' ht ht'
  have h := Close.of_coefficients (fun z hz ↦ (normalized_deriv (hd z hz)).differentiableAt)
    hp hm hg
  exact h.brackets ha hb hb' hd

end Quartic75.Cheb
