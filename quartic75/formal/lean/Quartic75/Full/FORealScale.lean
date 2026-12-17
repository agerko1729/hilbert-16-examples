import Quartic75.Full.FORealData

namespace Full75.CertReal
open Set
noncomputable section
set_option autoImplicit false
variable {w : ℝ}

theorem dom_subset : dom ⊆ wide := fun _ h => ⟨(by linarith only [h.1]),h.2⟩

theorem scale_bounds : 4/10^44 < 4*a^2 ∧ 4*a^2 < 36/10^44 := by
  constructor <;> nlinarith only [a_bounds.1, a_bounds.2]

theorem H_bounds (hw : w ∈ wide) : 0 ≤ H w ∧ H w < 1/10^8 := by
  exact ⟨mul_nonneg (by positivity) hw.1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw.2 (by positivity))
      (by linarith only [scale_bounds.2])⟩

theorem H_band (hw : w ∈ wide) : H w ∈ band :=
  ⟨by linarith only [(H_bounds hw).1], by linarith only [(H_bounds hw).2]⟩

theorem H_strip (hw : w ∈ dom) : H w ∈ strip := by
  refine ⟨?_,(H_bounds (dom_subset hw)).2⟩
  unfold H
  have h := mul_le_mul scale_bounds.1.le hw.1 (by positivity) (by positivity)
  linarith only [h]

end
end Full75.CertReal

