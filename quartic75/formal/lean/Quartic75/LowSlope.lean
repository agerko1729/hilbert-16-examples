import Quartic75.LateSlope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Eighteen exterior brackets below the probe t = 0.72

The ten rows give the exact rational intervals of the two slope tables.
The side of each clipped contour matters. The 18 tests include both
sides for central and annular contours. The signs in the table are for
I/|h|. The first five rows have estimates of the derivative in log t,
the remaining five of the derivative of I in the signed height h.

The endpoint order and separation are unconditional. The analytic
return comparisons, signs and slopes are hypotheses in `Bounds`.
-/

namespace Quartic75.Exterior.Low
open Set

/-- Numerators in units of 10⁻²⁵, ordered as in the two tables. -/
def lo : Fin 10 → ℕ :=
  ![1544, 22*10^21, 1469, 5*10^19, 22*10^21,
    (40099780596-10)*10^13, (113918311721-10)*10^13, (642262595813-10)*10^13,
    (114283626142-10)*10^13, (634596314226-10)*10^13]

def hi : Fin 10 → ℕ :=
  ![1546, 29*10^21, 1472, 10^20, 29*10^21,
    (40099780596+10)*10^13, (113918311721+10)*10^13, (642262595813+10)*10^13,
    (114283626142+10)*10^13, (634596314226+10)*10^13]

def row : Fin 18 → Fin 10 :=
  ![0,1,5,6,7, 0,1,5,6,7, 8,9, 2,3,4, 2,3,4]

def family : Fin 18 → Fin 6 :=
  ![0,0,0,0,0, 1,1,1,1,1, 2,2, 4,4,4, 5,5,5]

/-- Sign of the test I/|h| at the upper endpoint on the specified side. -/
def positive : Fin 18 → Bool :=
  ![false,true,false,true,false, true,false,true,false,true,
    true,false, true,false,true, false,true,false]

theorem row_order : ∀ j : Fin 10,
    0 < lo j ∧ lo j < hi j ∧ hi j < 72*10^23 := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem separation : ∀ j k : Fin 18,
    j < k → family j = family k → hi (row j) < lo (row k) := by
  decide +kernel

noncomputable section

private def energy (n : ℕ) : ℝ := Real.log ((n : ℝ) / 10^25)
def left (k : Fin 18) : ℝ := energy (lo (row k))
def right (k : Fin 18) : ℝ := energy (hi (row k))

private theorem energy_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    energy a < energy b :=
  Real.log_lt_log (div_pos (Nat.cast_pos.mpr ha) (by norm_num))
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num))

theorem order (k : Fin 18) :
    left k < right k ∧ right k < Real.log (72/100) := by
  obtain ⟨hl, hr, hc⟩ := row_order (row k)
  refine ⟨energy_lt hl hr, (energy_lt (hl.trans hr) hc).trans_eq ?_⟩
  unfold energy
  congr 1
  norm_num

theorem apart {j k : Fin 18} (hjk : j < k) (hf : family j = family k) :
    right j < left k := by
  obtain ⟨hl, hr, _⟩ := row_order (row j)
  exact energy_lt (hl.trans hr) (separation j k hjk hf)

theorem injective {x : Fin 18 → ℝ} (hx : ∀ k, x k ∈ Ioo (left k) (right k)) :
    Function.Injective (fun k => (family k, x k)) := by
  intro j k he
  obtain ⟨hf, heq⟩ := Prod.mk.inj he
  rcases lt_trichotomy j k with hjk | he' | hkj
  · exact ((ne_of_lt ((hx j).2.trans ((apart hjk hf).trans (hx k).1))) heq).elim
  · exact he'
  · exact ((ne_of_lt ((hx k).2.trans ((apart hkj hf.symm).trans (hx j).1))) heq.symm).elim

/-- The extra factor i converts the sign for absolute height into that for signed height. -/
def orientation (k : Fin 18) : ℝ := (if positive k then 1 else -1) * i (family k)

theorem abs_orientation (k : Fin 18) : |orientation k| = 1 := by
  unfold orientation
  rw [abs_mul, abs_i, mul_one]
  split <;> norm_num

def margin (k : Fin 18) : ℝ := if (row k).val < 5 then 1 else 1/10^14

/-- Each instance concerns the indicated contour and one closed interval in log t. -/
structure Bounds (m δ : ℝ) (I D : ℝ → ℝ) (k : Fin 18) : Prop where
  continuity : ContinuousOn D (Icc (left k) (right k))
  left_sign : margin k < -orientation k * test I m (i (family k)) (left k)
  right_sign : margin k < orientation k * test I m (i (family k)) (right k)
  value_error : ∀ F ∈ Icc (left k) (right k), |error D (test I m (i (family k))) F| ≤ δ
  diffD : ∀ F ∈ Ioo (left k) (right k), DifferentiableAt ℝ D F
  diffI : ∀ F ∈ Ioo (left k) (right k), DifferentiableAt ℝ I (height m (i (family k)) F)
  slope_error : ∀ F ∈ Ioo (left k) (right k),
    |deriv (error D (test I m (i (family k)))) F| ≤ δ
  slope : ∀ F ∈ Ioo (left k) (right k),
    if (row k).val < 5
    then 1000 < orientation k * deriv (test I m (i (family k))) F
    else 1/10^5 < orientation k * deriv I (height m (i (family k)) F)

private theorem abs_bound {k : Fin 18} {β x : ℝ} (h : β < orientation k * x) :
    β < |x| := by
  calc
    β < orientation k * x := h
    _ ≤ |orientation k * x| := le_abs_self _
    _ = |x| := by rw [abs_mul, abs_orientation, one_mul]

theorem slope_at_zero {m δ : ℝ} {I D : ℝ → ℝ} {k : Fin 18}
    (hm : 0 < m) (hb : Bounds m δ I D k)
    {F : ℝ} (hF : F ∈ Ioo (left k) (right k)) (hz : D F = 0) :
    (if (row k).val < 5 then 1000 - δ else m * (1/10^5) - (m+1)*δ) < |deriv D F| := by
  have hI := hb.diffI F hF
  have hd := hb.diffD F hF
  have he := hb.slope_error F hF
  have hi := i_ne_zero (family k)
  have hv := hb.slope F hF
  by_cases h : (row k).val < 5
  · rw [if_pos h] at hv ⊢
    exact direct_bound hd (hasDerivAt_test hi hI).differentiableAt he (abs_bound hv)
  · rw [if_neg h] at hv ⊢
    exact slope_bound hm hi hd hI (hb.value_error F ⟨hF.1.le, hF.2.le⟩) he (abs_bound hv) hz

theorem simple_root {m δ : ℝ} {I D : ℝ → ℝ} {k : Fin 18}
    (hm : 1 ≤ m) (hδ : δ < 1/10^14) (hb : Bounds m δ I D k) :
    ∃ F ∈ Ioo (left k) (right k), F < Real.log (72/100) ∧ D F = 0 ∧ deriv D F ≠ 0 := by
  obtain ⟨hab, hc⟩ := order k
  have hα : δ < margin k := by
    unfold margin
    split
    · exact hδ.trans (by norm_num)
    · exact hδ
  have hl := transfer_sign (by rw [abs_neg, abs_orientation]) hb.left_sign
    (hb.value_error _ ⟨le_rfl, hab.le⟩)
  have hr := transfer_sign (abs_orientation k) hb.right_sign
    (hb.value_error _ ⟨hab.le, le_rfl⟩)
  rw [neg_mul] at hl
  obtain ⟨F, hF, hz⟩ := exists_zero hab hb.continuity
    (neg_pos.mp ((sub_pos.mpr hα).trans hl)) ((sub_pos.mpr hα).trans hr)
  refine ⟨F, hF, hF.2.trans hc, hz, abs_pos.mp ?_⟩
  have hs := slope_at_zero (lt_of_lt_of_le zero_lt_one hm) hb hF hz
  apply lt_trans _ hs
  split
  · exact sub_pos.mpr (hδ.trans (by norm_num))
  · have h := mul_lt_mul_of_pos_left hδ (by linarith only [hm] : 0 < m+1)
    linarith only [h, hm]

/-- Distinctness is in the section label and energy. Geometric orbit separation
across section labels is an additional requirement. -/
theorem simple_roots {m δ : ℝ} {I D : Fin 6 → ℝ → ℝ}
    (hm : 1 ≤ m) (hδ : δ < 1/10^14)
    (hb : ∀ k, Bounds m δ (I (family k)) (D (family k)) k) :
    ∃ x : Fin 18 → ℝ, Function.Injective (fun k => (family k, x k)) ∧
      ∀ k, x k ∈ Ioo (left k) (right k) ∧ x k < Real.log (72/100) ∧
        D (family k) (x k) = 0 ∧ deriv (D (family k)) (x k) ≠ 0 := by
  choose x hx using fun k => simple_root hm hδ (hb k)
  exact ⟨x, injective (fun k => (hx k).1), hx⟩

end
end Quartic75.Exterior.Low

