import Quartic77.Upper.Full.GridModel

/-! The inner and outer integer checks on two complex disks control
the same polynomial at every intermediate radius. -/
namespace Whole77.Bivariate
open Set
noncomputable section
set_option autoImplicit false

def disk (f : ℂ→ℂ) (r b : ℝ) : Prop := ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ b

theorem annulus {f : ℂ→ℂ} (hf : Differentiable ℂ f) {a b : ℝ} (ha : 0 < a) {n : ℕ}
    (inner : disk f a (b*a^n)) (outer : disk f 1 b) {z : ℂ} (hl : a ≤ ‖z‖) (hu : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ b*‖z‖^n := by
  let s := (norm : ℂ→ℝ) ⁻¹' Ioo a 1
  have ho : IsOpen s := isOpen_Ioo.preimage continuous_norm
  have hs : closure s ⊆ (norm : ℂ→ℝ) ⁻¹' Icc a 1 := closure_minimal
    (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_norm)
  have hb : Bornology.IsBounded s := Metric.isBounded_ball.subset
    (show s ⊆ Metric.ball 0 1 by intro x hx;rw [Metric.mem_ball,dist_zero_right];exact hx.2)
  let φ := fun z : ℂ => f z/z^n
  have he (x : ℂ) (hx : a ≤ ‖x‖) : ‖φ x‖ ≤ b ↔ ‖f x‖ ≤ b*‖x‖^n := by
    rw [show ‖φ x‖ = ‖f x‖/‖x‖^n by unfold φ;rw [norm_div,norm_pow],div_le_iff₀ (pow_pos (ha.trans_le hx) n)]
  have hd : DifferentiableOn ℂ φ (closure s) := by
    intro x hx
    have hp := norm_pos_iff.mp (ha.trans_le (hs hx).1)
    exact ((hf x).div (differentiableAt_id.pow n) (pow_ne_zero _ hp)).differentiableWithinAt
  have endpoint (x : ℂ) (hxl : a ≤ ‖x‖) (hxu : ‖x‖ ≤ 1) (hn : x∉s) : ‖f x‖ ≤ b*‖x‖^n := by
    by_cases hc : ‖x‖=a
    · rw [hc];exact inner x hc.le
    have hy : ‖x‖=1 := by
      by_contra! h'
      exact hn ⟨lt_of_le_of_ne hxl (Ne.symm hc),lt_of_le_of_ne hxu h'⟩
    rw [hy,one_pow,mul_one];exact outer x hxu
  have bound : ∀ x∈frontier s, ‖φ x‖ ≤ b := by
    intro x hx
    rw [frontier,ho.interior_eq] at hx
    exact (he x (hs hx.1).1).mpr (endpoint x (hs hx.1).1 (hs hx.1).2 hx.2)
  by_cases hz : z∈s
  · exact (he _ hl).mp (Complex.norm_le_of_forall_mem_frontier_norm_le hb hd.diffContOnCl bound (subset_closure hz))
  · exact endpoint z hl hu hz

end
end Whole77.Bivariate
