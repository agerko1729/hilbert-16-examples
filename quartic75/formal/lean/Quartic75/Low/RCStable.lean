import Quartic75.Low.RCInv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Stability on a panel traversed in the decreasing direction -/
namespace EllipseRef
open Set
noncomputable section
set_option autoImplicit false

local notation "I" => Icc (-1:ℝ) 1

/-- Normalize the integrating factor at the evaluation point. Its
value never exceeds one on the preceding segment, so an inherited
error at the left endpoint cannot grow. -/
theorem Inv.stable {u v x y t : ℝ} {s : State} {f g F G : ℝ → ℝ}
    (h : Inv u v x y s f g)
    (he : ∀ t, |t| ≤ 1 → |op u v x y t (f t) (g t)| ≤ (budget:ℝ))
    (hp : ∀ t ∈ I, 0 < F t) (ha : AntitoneOn F I)
    (hd : ∀ t ∈ I, HasDerivAt F (G t) t)
    (hr : ∀ t ∈ I, op u v x y t (F t) (G t) = 0)
    (hl : ∀ t ∈ I, 1/100 ≤ 1+u*t+v*t^2) (ht : t ∈ I) :
    |f t-F t| ≤ |(s.lo:ℝ)-F (-1)| + 200*(budget:ℝ) := by
  let D := fun z : ℝ => 1+u*z+v*z^2
  let M := fun z => F t / F z
  let E := fun z => (f z-F z)*M z
  let R := fun z => op u v x y z (f z) (g z) / D z * M z
  have hz' {z : ℝ} (hz : z ∈ Icc (-1:ℝ) t) : z ∈ I := ⟨hz.1,hz.2.trans ht.2⟩
  have hm (z : ℝ) (hz : z ∈ Icc (-1:ℝ) t) : |M z| ≤ 1 := by
    unfold M
    rw [abs_of_pos (div_pos (hp _ ht) (hp _ (hz' hz)))]
    exact (div_le_one (hp _ (hz' hz))).mpr (ha (hz' hz) ht hz.2)
  have hd' (z : ℝ) (hz : z ∈ Icc (-1:ℝ) t) :
      HasDerivWithinAt E (R z) (Icc (-1:ℝ) t) z := by
    have hn := (hp z (hz' hz)).ne'
    have hh : D z ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hl z (hz' hz)))
    have hf := hd z (hz' hz)
    have ha' : G z = (x+(y-v)*z)*F z / D z := by
      apply (eq_div_iff hh).mpr
      have hv := hr z (hz' hz)
      unfold D op at *
      linarith only [hv]
    apply HasDerivAt.hasDerivWithinAt
    apply (((h.der z).sub hf).mul ((hasDerivAt_const z (F t)).div hf hn)).congr_deriv
    dsimp only [R,M,Pi.sub_apply,Pi.div_apply]
    rw [ha']
    field_simp
    unfold op D
    ring
  have he' (z : ℝ) (hz : z ∈ Icc (-1:ℝ) t) : ‖R z‖ ≤ 100*(budget:ℝ) := by
    have hD : 1/100 ≤ D z := hl z (hz' hz)
    change |R z| ≤ _
    unfold R
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hm z hz)).trans
    rw [abs_div,abs_of_pos (lt_of_lt_of_le (by norm_num) hD)]
    exact (div_le_div₀ budget_nn (he z (abs_le.mpr (hz' hz))) (by norm_num) hD).trans_eq (by ring)
  have h₀ : (-1:ℝ) ∈ Icc (-1:ℝ) t := ⟨le_rfl,ht.1⟩
  have h₁ : t ∈ Icc (-1:ℝ) t := ⟨ht.1,le_rfl⟩
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd' he' (convex_Icc _ _) h₀ h₁
  simp only [Real.norm_eq_abs] at hv
  have hu : |t-(-1)| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hF := hv.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) budget_nn))
  have hl' : |E (-1)| ≤ |(s.lo:ℝ)-F (-1)| := by
    unfold E
    rw [h.lo,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hm (-1) h₀)
  have hr' : E t = f t-F t := by unfold E M; rw [div_self (hp _ ht).ne',mul_one]
  rw [← hr']
  linarith only [abs_sub_abs_le_abs_sub (E t) (E (-1)),hF,hl']

#print axioms Inv.stable

end
end EllipseRef
