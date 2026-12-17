import Quartic75.Exterior.EAVal
namespace Annular75.Ctrl
noncomputable section
open Filter
open scoped Topology
variable {j : Bool} {f g : FN} {C D k : ℝ}

theorem add (h : Ctrl j f C) (w : Ctrl j g D) :
    Ctrl j (fun b x t => f b x t + g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).add (w.smooth b x t ht),
    h.val.add w.val, ?_, ?_⟩
  · refine (h.fst.add w.fst).congr ?_
    intro b x t ht
    exact ((h.deriv1 b ht).add (w.deriv1 b ht)).deriv.symm
  · refine (h.snd.add w.snd).congr ?_
    intro b x t ht
    exact ((h.deriv2 b ht).add (w.deriv2 b ht)).deriv.symm

theorem sub (h : Ctrl j f C) (w : Ctrl j g D) :
    Ctrl j (fun b x t => f b x t - g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).sub (w.smooth b x t ht),
    h.val.sub w.val, ?_, ?_⟩
  · refine (h.fst.sub w.fst).congr ?_
    intro b x t ht
    exact ((h.deriv1 b ht).sub (w.deriv1 b ht)).deriv.symm
  · refine (h.snd.sub w.snd).congr ?_
    intro b x t ht
    exact ((h.deriv2 b ht).sub (w.deriv2 b ht)).deriv.symm

theorem mul (h : Ctrl j f C) (w : Ctrl j g D) :
    Ctrl j (fun b x t => f b x t * g b x t) (4*C*D) := by
  have hC := h.val.nonneg
  have hD := w.val.nonneg
  have h1 : 2*C*D ≤ 4*C*D := by gcongr; norm_num
  have h2 : 2*C*D + 2*C*D ≤ 4*C*D := le_of_eq (by ring)
  refine ⟨fun b x t ht => (h.smooth b x t ht).mul (w.smooth b x t ht),
    (h.val.mul w.val).mono h1, ?_, ?_⟩
  · refine (((h.fst.mul w.val).add (h.val.mul w.fst)).mono h2).congr ?_
    intro b x t ht
    exact ((h.deriv1 b ht).mul (w.deriv1 b ht)).deriv.symm
  · refine (((h.snd.mul w.val).add (h.val.mul w.snd)).mono h2).congr ?_
    intro b x t ht
    exact ((h.deriv2 b ht).mul (w.deriv2 b ht)).deriv.symm

theorem neg (h : Ctrl j f C) : Ctrl j (fun b x t => -f b x t) C :=
  ⟨fun b x t ht => (h.smooth b x t ht).neg, h.val.neg,
    h.fst.neg.congr (fun b _ _ ht => (h.deriv1 b ht).neg.deriv.symm),
    h.snd.neg.congr (fun b _ _ ht => (h.deriv2 b ht).neg.deriv.symm)⟩

theorem inv (h : Ctrl j f C) (hk : 0 < k) (hl : ∀ b X t, tile j X t → 1/k ≤ f b X t) :
    Ctrl j (fun b x t => (f b x t)⁻¹) (4*(k+1)^3*(C+1)^2) := by
  have hC := h.val.nonneg
  have h' : k + k^2*C ≤ 4*(k+1)^3*(C+1)^2 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hp (b x t) (ht : tile j x t) := ((one_div_pos.mpr hk).trans_le (hl b x t ht)).ne'
  refine ⟨fun b x t ht => (h.smooth b x t ht).inv (hp b x t ht),
    (h.val.inv hk hl).mono h',?_,?_⟩
  · exact (h.val.inverseDerivative h.fst hk hl).congr
      (fun b x t ht => ((h.deriv1 b ht).inv (hp b x t ht)).deriv.symm)
  · exact (h.val.inverseDerivative h.snd hk hl).congr
      (fun b x t ht => ((h.deriv2 b ht).inv (hp b x t ht)).deriv.symm)

theorem congr (h : Ctrl j f C)
    (he : ∀ b x t, tile j x t →
      Function.uncurry (f b) =ᶠ[𝓝 (x,t)] Function.uncurry (g b)) : Ctrl j g C := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).congr_of_eventuallyEq (he b x t ht).symm,
    h.val.congr (fun b x t ht => (he b x t ht).self_of_nhds), ?_, ?_⟩
  · apply h.fst.congr
    intro b x t ht
    have hc : ContinuousAt (fun z : ℝ => (z,t)) x := by fun_prop
    exact ((he b x t ht).comp_tendsto hc).deriv_eq
  · apply h.snd.congr
    intro b x t ht
    have hc : ContinuousAt (fun z : ℝ => (x,z)) t := by fun_prop
    exact ((he b x t ht).comp_tendsto hc).deriv_eq

end
end Annular75.Ctrl
