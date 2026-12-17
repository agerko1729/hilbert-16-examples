import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slope estimates for the exterior return

The section coordinate is the unperturbed energy F. D is the actual
normalized return displacement and P its limiting test. The slopes
of I as a function of signed height and of P as a function of F
have different meanings. The lemma slope_bound relates them.
-/

noncomputable section
namespace Quartic75.Exterior
open Set

def height (m i F : ℝ) : ℝ := i * Real.exp (m * F)
def test (I : ℝ → ℝ) (m i F : ℝ) : ℝ := I (height m i F) / height m i F
def error (D P : ℝ → ℝ) (F : ℝ) : ℝ := D F - P F

/-- Families 0 and 1 are lower and upper central, 2 and 3 lower and
upper major, 4 and 5 lower and upper annular. -/
def i (fam : Fin 6) : ℝ := if fam.val < 2 then 1 else -1

theorem abs_i (fam : Fin 6) : |i fam| = 1 := by
  unfold i
  split <;> simp

theorem i_ne_zero (fam : Fin 6) : i fam ≠ 0 := by
  unfold i
  split <;> simp

/-- Signs in the tables are given for the normalization by absolute height. -/
theorem unsigned_test (fam : Fin 6) (I : ℝ → ℝ) (m F : ℝ) :
    i fam * test I m (i fam) F = I (height m (i fam) F) / |height m (i fam) F| := by
  unfold test height i
  split <;> simp [abs_of_pos (Real.exp_pos _), div_neg]

theorem hasDerivAt_height (m i F : ℝ) :
    HasDerivAt (height m i) (m * height m i F) F := by
  have h := (((hasDerivAt_id F).const_mul m).exp).const_mul i
  simpa [height, mul_comm, mul_left_comm, mul_assoc] using h

theorem hasDerivAt_test {I : ℝ → ℝ} {m i F : ℝ} (hi : i ≠ 0)
    (hI : DifferentiableAt ℝ I (height m i F)) :
    HasDerivAt (test I m i)
      (m * (deriv I (height m i F) - test I m i F)) F := by
  have hn : height m i F ≠ 0 := mul_ne_zero hi (Real.exp_ne_zero _)
  have hh := hasDerivAt_height m i F
  have h := (hI.hasDerivAt.comp F hh).div hh hn
  have he : (deriv I (height m i F) * (m * height m i F) * height m i F -
        I (height m i F) * (m * height m i F)) / height m i F ^ 2 =
        m * (deriv I (height m i F) - test I m i F) := by
    unfold test
    field_simp
  change HasDerivAt (test I m i) _ F at h
  simpa only [Function.comp_apply, he] using h

/-- The signs are oriented so that a positive bound suffices at either end. -/
theorem transfer_sign {D P : ℝ → ℝ} {s F δ α : ℝ}
    (hs : |s| = 1) (hα : α < s * P F) (herr : |error D P F| ≤ δ) :
    α - δ < s * D F := by
  have h : |s * error D P F| ≤ δ := by rwa [abs_mul, hs, one_mul]
  have hn := (abs_le.mp h).1
  unfold error at hn
  rw [mul_sub] at hn
  linarith only [hn, hα]

theorem direct_bound {D P : ℝ → ℝ} {F δ β : ℝ}
    (hd : DifferentiableAt ℝ D F) (hp : DifferentiableAt ℝ P F)
    (he : |deriv (error D P) F| ≤ δ) (hv : β < |deriv P F|) :
    β - δ < |deriv D F| := by
  have hf : deriv (error D P) F = deriv D F - deriv P F :=
    (hd.hasDerivAt.sub hp.hasDerivAt).deriv
  rw [hf, abs_sub_comm] at he
  have ha := abs_sub_abs_le_abs_sub (deriv P F) (deriv D F)
  linarith only [he, hv, ha]

/-- At a return zero the limiting normalized test has magnitude at most δ. -/
theorem slope_bound {D I : ℝ → ℝ} {m i F δ β : ℝ} (hm : 0 < m) (hi : i ≠ 0)
    (hd : DifferentiableAt ℝ D F) (hI : DifferentiableAt ℝ I (height m i F))
    (he : |error D (test I m i) F| ≤ δ)
    (he' : |deriv (error D (test I m i)) F| ≤ δ)
    (hv : β < |deriv I (height m i F)|) (hz : D F = 0) :
    m * β - (m + 1) * δ < |deriv D F| := by
  rw [error, hz, zero_sub, abs_neg] at he
  have hm' := hasDerivAt_test hi hI
  have hb : β - δ < |deriv I (height m i F) - test I m i F| := by
    have h := abs_sub_abs_le_abs_sub (deriv I (height m i F)) (test I m i F)
    linarith only [h, hv, he]
  have hq : m * (β - δ) < |deriv (test I m i) F| := by
    rw [hm'.deriv, abs_mul, abs_of_pos hm]
    exact mul_lt_mul_of_pos_left hb hm
  have h := direct_bound hd hm'.differentiableAt he' hq
  linarith only [h]

/-- IVT on a compact bracket with strict signs of either orientation. -/
theorem exists_zero {D : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hc : ContinuousOn D (Icc a b))
    (hl : s * D a < 0) (hr : 0 < s * D b) :
    ∃ F ∈ Ioo a b, D F = 0 := by
  let V := fun F : ℝ => s * D F
  have hv : ContinuousOn V (Icc a b) := continuousOn_const.mul hc
  obtain ⟨F, hF, h0⟩ := intermediate_value_Icc hab.le hv ⟨hl.le, hr.le⟩
  have hs : s ≠ 0 := by
    intro he
    rw [he, zero_mul] at hr
    exact lt_irrefl _ hr
  have hl' : a ≠ F := fun he => ne_of_lt hl (he ▸ h0)
  have hr' : F ≠ b := fun he => ne_of_gt hr (he ▸ h0)
  exact ⟨F, ⟨lt_of_le_of_ne hF.1 hl', lt_of_le_of_ne hF.2 hr'⟩,
    (mul_eq_zero.mp h0).resolve_left hs⟩

end Quartic75.Exterior
