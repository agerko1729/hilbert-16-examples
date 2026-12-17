import Quartic77.Flow.CCAngular

/-! # Extension of Flow.CCAngular down to deficits of order 10⁻⁴⁰³⁷ -/
set_option exponentiation.threshold 12500
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Center77.Wider
noncomputable section
set_option autoImplicit false

theorem inverse_pair {z w : ℝ} (h : PairBound fine (G^29) z w)
    (hz : 1/10^4041 ≤ z) (hw : 1/10^4041 ≤ w) :
    PairBound broad (10^4041) z⁻¹ w⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := h.inv_bounds (by positivity) hz hw
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  have hi : 10^4041*G^54 ≤ G^65 := (G_step (G_ge 4041 (by decide)) 54).trans (G_mono (by decide))
  unfold fine broad
  calc
    _ = 10^4041*(10^4041*G^54)*tiny := by ring
    _ ≤ 10^4041*G^65*tiny := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by positivity)) tiny_pos.le
    _ = _ := by ring

end
end Center77.Wider
