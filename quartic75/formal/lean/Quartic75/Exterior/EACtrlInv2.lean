import Quartic75.Exterior.EACtrl2

/-! # Inversion with a uniform denominator bound -/
namespace Annular75.Ctrl2
open Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {f : FN} {C k E : ℝ}

theorem inv (h : Ctrl2 j f C) (hk : 0 < k) (hl : ∀ b x t, tile j x t → 1/k ≤ f b x t)
    (hu : 4*(k+1)^3*(C+1)^2 ≤ E) :
    Ctrl2 j (fun b x t => (f b x t)⁻¹) (E+16*C*E^2) := by
  have hp (b x t) (ht : tile j x t) := (one_div_pos.mpr hk).trans_le (hl b x t ht)
  have hg := (h.ctrl0.inv hk hl).mono hu
  have hC := h.ctrl0.val.nonneg
  have hE := hg.val.nonneg
  have h1 : E ≤ E+16*C*E^2 := le_add_of_nonneg_right (by positivity)
  have h2 : 4*C*(4*E*E) ≤ E+16*C*E^2 := by linarith only [hE]
  have hpos (b x t) (ht : tile j x t) : ∀ᶠ z in 𝓝 (x,t), 0 < f b z.1 z.2 :=
    (h.smooth b x t ht).continuousAt.eventually (lt_mem_nhds (hp b x t ht))
  refine ⟨fun b x t ht => (h.smooth b x t ht).inv (hp b x t ht).ne',hg.mono h1,?_,?_⟩
  · apply ((h.ctrl1.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d1_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]
  · apply ((h.ctrl2.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d2_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]

end
end Annular75.Ctrl2
