import Quartic75.Variation
import Quartic75.FieldData
import Mathlib.Tactic.GCongr

/-!
# Error in the derivative of the normalized displacement

The geometric inputs are bounds on the rate integral, its deviation
from the comparison slope and the endpoint corrections. The constants
in `exterior_slope` are those of the exterior passage estimate.
-/

noncomputable section
namespace Quartic75.Variation

lemma normalized_eq (σ J b₀ b₁ : ℝ) (hs : σ ≠ 0) (hb : 1 - σ*b₁ ≠ 0) :
    (multiplier σ J b₀ b₁ - 1) / σ =
      (Real.exp (σ*J) - 1) / σ + Real.exp (σ*J) * (b₁ - b₀) / (1 - σ*b₁) := by
  unfold multiplier
  field_simp
  ring

lemma multiplier_pos {σ J b₀ b₁ : ℝ}
    (h₀ : |σ*b₀| ≤ 1/2) (h₁ : |σ*b₁| ≤ 1/2) :
    0 < multiplier σ J b₀ b₁ := by
  have hi : 0 < 1 - σ*b₀ := by linarith [le_abs_self (σ*b₀)]
  have hf : 0 < 1 - σ*b₁ := by linarith [le_abs_self (σ*b₁)]
  exact div_pos (mul_pos (Real.exp_pos _) hi) hf

/-- Error estimate valid for either sign of the scaling parameter. -/
theorem normalized_error {σ J b₀ b₁ L : ℝ} (hs : σ ≠ 0)
    (hj : |σ*J| ≤ 1/2) (hb : |σ*b₁| ≤ 1/2) :
    |(multiplier σ J b₀ b₁ - 1)/σ - L| ≤
      |σ| * J^2 + 4 * |b₁ - b₀| + |J-L| := by
  have hden : 1/2 ≤ 1 - σ*b₁ := by linarith [le_abs_self (σ*b₁)]
  have hpos : 0 < 1 - σ*b₁ := by linarith
  have hx : |σ*J| ≤ 1 := hj.trans (by norm_num)
  have he : Real.exp (σ*J) ≤ 2 := by
    have h := Real.abs_exp_sub_one_le hx
    linarith [le_abs_self (Real.exp (σ*J) - 1)]
  let A := (Real.exp (σ*J) - 1) / σ - J
  let B := Real.exp (σ*J) * (b₁ - b₀) / (1 - σ*b₁)
  have ha : |A| ≤ |σ| * J^2 := by
    have e : A = (Real.exp (σ*J) - 1 - σ*J) / σ := by
      unfold A
      field_simp
    rw [e, abs_div, div_le_iff₀ (abs_pos.mpr hs)]
    calc
      _ ≤ (σ*J)^2 := Real.abs_exp_sub_one_sub_id_le hx
      _ = |σ| * J^2 * |σ| := by rw [mul_pow, ← sq_abs σ]; ring
  have hb' : |B| ≤ 4 * |b₁ - b₀| := by
    unfold B
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      _ ≤ 2 * |b₁ - b₀| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ = 4 * |b₁ - b₀| * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have h : (multiplier σ J b₀ b₁ - 1)/σ - L = A + B + (J-L) := by
    rw [normalized_eq σ J b₀ b₁ hs hpos.ne']
    unfold A B
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add_left
    ((abs_add_le _ _).trans (add_le_add ha hb')) _)

/-- The large exponent is used symbolically throughout. -/
private lemma rescale {σ δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : |σ| ≤ δ^999) {n : ℕ} (hn : 2+n ≤ 999) : |σ| / δ^n ≤ δ^2 := by
  rw [div_le_iff₀ (pow_pos hd _), ← pow_add]
  exact hs.trans (pow_le_pow_of_le_one hd.le hd' hn)

lemma small_product {σ δ A : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hs : |σ| ≤ δ^999) {n : ℕ} (hn : 2+n ≤ 999) (ha : |A| ≤ 1/δ^n) :
    |σ*A| ≤ 1/2 := by
  rw [abs_mul]
  calc
    _ ≤ |σ| * (1/δ^n) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = |σ| / δ^n := by ring
    _ ≤ δ^2 := rescale hd (hd'.trans (by norm_num)) hs hn
    _ ≤ 1/2 := by nlinarith only [hd, hd']

/-- Consequences of the geometric error bounds for a single passage. -/
theorem exterior_slope {δ σ J b₀ b₁ L : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hs : σ ≠ 0) (hs' : |σ| ≤ δ^999)
    (hj : |J| ≤ 1/δ^13) (hi : |b₀| ≤ 1/δ^24) (hf : |b₁| ≤ 1/δ^24)
    (hb : |b₁-b₀| ≤ 2 * |σ| / δ^37) (he : |J-L| ≤ δ^35) :
    0 < multiplier σ J b₀ b₁ ∧ |(multiplier σ J b₀ b₁ - 1)/σ - L| < δ := by
  have hd1 : δ ≤ 1 := hd'.trans (by norm_num)
  have hsj := small_product hd hd' hs' (n := 13) (by decide) hj
  have hsi := small_product hd hd' hs' (n := 24) (by decide) hi
  have hsf := small_product hd hd' hs' (n := 24) (by decide) hf
  refine ⟨multiplier_pos hsi hsf, (normalized_error hs hsj hsf).trans_lt ?_⟩
  have h₁ : |σ| * J^2 ≤ δ^2 := by
    rw [← sq_abs J]
    calc
      _ ≤ |σ| * (1/δ^13)^2 := by gcongr
      _ = |σ| / δ^26 := by rw [div_pow, ← pow_mul, one_pow]; ring
      _ ≤ _ := rescale hd hd1 hs' (by decide)
  have h₂ : |b₁-b₀| ≤ 2*δ^2 :=
    hb.trans (by rw [mul_div_assoc]; gcongr; exact rescale hd hd1 hs' (by decide))
  have h₃ : |J-L| ≤ δ^2 := he.trans (pow_le_pow_of_le_one hd.le hd1 (by decide))
  have h₄ : 10*δ^2 < δ := by nlinarith only [hd, hd']
  linarith only [h₁,h₂,h₃,h₄]

/-- The rational coefficients of the fixed field satisfy the smallness
conditions of the slope estimate. -/
theorem exterior_parameters :
    let δ := (Data.tol : ℝ)
    let σ := (Data.eps : ℝ) * (Data.gamma : ℝ)
    0 < δ ∧ δ ≤ 1/100 ∧ 0 < σ ∧ |σ| ≤ δ^999 := by
  have ht : 0 < Data.tol := pow_pos (by norm_num) _
  have ht' : Data.tol ≤ 1/100 := calc
    Data.tol ≤ (1/10 : ℚ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = _ := by norm_num
  have hg : 0 < Data.gamma := lt_of_lt_of_le (by norm_num) Data.gamma_bounds.1
  have hg' : Data.gamma ≤ 1 := Data.gamma_bounds.2.trans (by norm_num)
  have hd : 0 < (Data.tol : ℝ) := Rat.cast_pos.mpr ht
  have hd' : (Data.tol : ℝ) ≤ 1/100 := by
    have h : (Data.tol : ℝ) ≤ ((1/100 : ℚ) : ℝ) := Rat.cast_le.mpr ht'
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hs := mul_pos Data.eps_pos hg
  have hs' : Data.eps * Data.gamma ≤ Data.tol ^ 999 := calc
    _ ≤ Data.eps := mul_le_of_le_one_right Data.eps_pos.le hg'
    _ = Data.tol ^ 1000 := Data.eps_eq
    _ ≤ _ := pow_le_pow_of_le_one ht.le (ht'.trans (by norm_num)) (by decide)
  have hpos : 0 < (Data.eps : ℝ) * (Data.gamma : ℝ) := by
    rw [← Rat.cast_mul, Rat.cast_pos]
    exact hs
  refine ⟨hd, hd', hpos, ?_⟩
  rw [abs_of_pos hpos, ← Rat.cast_mul, ← Rat.cast_pow, Rat.cast_le]
  exact hs'

/-- Transfer an estimate for the rate integral to the actual derivative
of the normalized displacement. The multiplier hypothesis is provided by
`passage_deriv` and the parameter bounds by `exterior_parameters`. -/
theorem displacement_deriv {P I : ℝ → ℝ} {F δ σ J b₀ b₁ L : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hs : σ ≠ 0) (hs' : |σ| ≤ δ^999)
    (hp : HasDerivAt P (multiplier σ J b₀ b₁) F) (hl : HasDerivAt I L F)
    (hj : |J| ≤ 1/δ^13) (hi : |b₀| ≤ 1/δ^24) (hf : |b₁| ≤ 1/δ^24)
    (hb : |b₁-b₀| ≤ 2 * |σ| / δ^37) (he : |J-L| ≤ δ^35) :
    0 < deriv P F ∧ |deriv (fun x => (P x - x)/σ - I x) F| < δ := by
  have hh := exterior_slope hd hd' hs hs' hj hi hf hb he
  have h := (((hp.sub (hasDerivAt_id' F)).div_const σ).sub hl).deriv
  change deriv (fun x => (P x - x) / σ - I x) F = _ at h
  rw [hp.deriv, h]
  exact hh

end Quartic75.Variation
