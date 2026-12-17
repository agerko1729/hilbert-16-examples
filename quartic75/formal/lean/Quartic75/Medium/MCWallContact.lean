import Quartic75.Medium.MCWallSlope

/-! # Matching the two wall points for an open band of right endpoints -/
namespace MidChord
open Quartic75 Dyadic Set
noncomputable section
set_option autoImplicit false
variable {b : ℝ}
local notation "ξ" => Contact.xi

namespace Wall

theorem gap (hb : b ∈ right) :
    (9/10000)^2 ≤ Chart.T - f b ∧ Chart.T - f b ≤ 23/20*(189/100000)^2 := by
  obtain ⟨hl,hu⟩ := height (right_sub hb)
  have h₁ : 9/10000 ≤ b-ξ := by linarith only [hb.1,turning.2]
  have h₂ : b-ξ ≤ 189/100000 := by linarith only [hb.2,turning.1]
  exact ⟨(pow_le_pow_left₀ (by norm_num) h₁ 2).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [h₁]) h₂ 2) (by norm_num))⟩

theorem matched (hb : b ∈ right) : A b ∈ left ∧ f (A b) = f b := by
  unfold A
  apply Classical.epsilon_spec (p := fun x => x ∈ left ∧ f x = f b)
  have S : Icc (24/10000:ℝ) (38/10000) ⊆ domain :=
    fun x hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hab : (24/10000:ℝ) ≤ 38/10000 := by norm_num
  have h₁ := (height (S ⟨le_rfl,hab⟩)).1
  have h₂ := (height (S ⟨hab,le_rfl⟩)).2
  obtain ⟨hl,hu⟩ := gap hb
  have l : f (24/10000) < f b := by
    nlinarith only [hu,h₁,turning.1,sq_nonneg (ξ-453/100000)]
  have r : f b < f (38/10000) := by
    nlinarith only [hl,h₂,turning.1,turning.2]
  have hc : ContinuousOn f (Icc (24/10000:ℝ) (38/10000)) :=
    fun _ hx => (f_der (S hx)).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo hab hc ⟨l,r⟩

end Wall

theorem av (hb : b ∈ right) : A b ∈ left := (Wall.matched hb).1

theorem a_eq (hb : b ∈ right) : f (A b) = f b := (Wall.matched hb).2

theorem v_bounds (hb : b ∈ right) : 0 < v b ∧ v b ≤ 3/1000 := by
  obtain ⟨hl,hu⟩ := Wall.gap hb
  unfold v
  exact ⟨Real.sqrt_pos.mpr (by linarith only [hl]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩⟩

theorem contacts (hb : b ∈ right) : ChordForm.Contacts (v b) (A b) b := by
  have hv : f b = Chord.energy Chart.T (v b) := by
    unfold Chord.energy v
    rw [Real.sq_sqrt (by linarith only [(Wall.gap hb).1])]
    ring
  have ha := av hb
  exact ⟨by linarith only [ha.1],by linarith only [ha.2,Wall.turning.1],
    by linarith only [hb.1,Wall.turning.2],by linarith only [hb.2],(a_eq hb).trans hv,hv⟩

theorem h_bounds (hb : b ∈ right) : 2/1000 < h b ∧ h b < 37 := by
  obtain ⟨hl,hu⟩ := Wall.gap hb
  unfold h
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

private theorem h_has (hb : b ∈ right) : HasDerivAt h (3000^2*(-df b)) b := by
  exact ((f_der (right_sub hb)).const_sub Chart.T).const_mul (3000^2)

theorem h_der (hb : b ∈ right) : HasDerivAt h (deriv h b) b :=
  (h_has hb).differentiableAt.hasDerivAt

theorem h_slope (hb : b ∈ right) : 1 ≤ deriv h b ∧ deriv h b ≤ 10^6 := by
  rw [(h_has hb).deriv]
  obtain ⟨hl,hu⟩ := Wall.right_slope hb
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

theorem left_inverse {x y : ℝ} (hx : x ∈ left) (hy : y ∈ left) :
    |x-y| ≤ 1000*|f x-f y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm x,abs_sub_comm (f x)]
    exact this hy hx (le_of_not_ge h)
  have S : Convex ℝ left := convex_Ioo _ _
  have hm : (1/1000)*(x-y) ≤ f x - f y :=
    S.mul_sub_le_image_sub_of_le_deriv
      (fun _ hu => (f_der (left_sub hu)).continuousAt.continuousWithinAt)
      (fun _ hu => (f_der (left_sub (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun _ hu => (left_slope (interior_subset hu)).trans_eq
        (f_der (left_sub (interior_subset hu))).deriv.symm) y hy x hx h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [hm,le_abs_self (f x-f y)]

end
end MidChord
