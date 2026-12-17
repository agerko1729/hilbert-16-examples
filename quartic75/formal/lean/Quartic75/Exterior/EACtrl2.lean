import Quartic75.Exterior.EACtrl

/-! # Estimates on two derivatives of functions on the annular charts -/
namespace Annular75
open Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

structure Ctrl2 (j : Bool) (f : FN) (C : ℝ) : Prop where
  smooth : ∀ b v u, tile j v u → ContDiffAt ℝ 2 (uncurry (f b)) (v,u)
  ctrl0 : Ctrl j f C
  ctrl1 : Ctrl j (fun b => d1 (f b)) C
  ctrl2 : Ctrl j (fun b => d2 (f b)) C

namespace Ctrl2
variable {j : Bool} {f g : FN} {C D : ℝ}

theorem mono (h : Ctrl2 j f C) (hd : C ≤ D) : Ctrl2 j f D :=
  ⟨h.smooth,h.ctrl0.mono hd,h.ctrl1.mono hd,h.ctrl2.mono hd⟩

theorem of_scalar {m : Bool → ℝ} (h : Val j (fun b _ _ => m b) C) :
    Ctrl2 j (fun b _ _ => m b) C := by
  have hz : Ctrl j (fun _ _ _ => (0:ℝ)) C := Ctrl.const (by simpa using h.nonneg)
  refine ⟨fun _ _ _ _ => contDiffAt_const,Ctrl.of_scalar h,?_,?_⟩
  · exact hz.congr (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact hz.congr (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d2])

theorem const {z : ℝ} (hz : |z| ≤ C) : Ctrl2 j (fun _ _ _ => z) C :=
  of_scalar (Val.const hz)

theorem ep : Ctrl2 j (fun b _ _ => Annular75.ep b) tiny := of_scalar Ctrl.ep.val

theorem w : Ctrl2 j (fun _ w _ => w) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,Ctrl.w,?_,?_⟩
  · exact (Ctrl.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact (Ctrl.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d2])

theorem u : Ctrl2 j (fun _ _ u => u) 1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_snd,Ctrl.u,?_,?_⟩
  · exact (Ctrl.const (show |(0:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d1])
  · exact (Ctrl.const (show |(1:ℝ)| ≤ 1 by norm_num)).congr
      (by intros; exact Eventually.of_forall fun z => by simp [uncurry,d2])

theorem congr (h : Ctrl2 j f C)
    (he : ∀ b x t, tile j x t → uncurry (f b) =ᶠ[𝓝 (x,t)] uncurry (g b)) : Ctrl2 j g C := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).congr_of_eventuallyEq (he b x t ht).symm,
    h.ctrl0.congr he,?_,?_⟩
  · apply h.ctrl1.congr
    intro b x t ht
    filter_upwards [eventually_eventually_nhds.2 (he b x t ht)] with z hz
    have eqn : uncurry (f b) =ᶠ[𝓝 z] uncurry (g b) := hz
    have hc : ContinuousAt (fun q : ℝ => (q,z.2)) z.1 := by fun_prop
    exact (eqn.comp_tendsto hc).deriv_eq
  · apply h.ctrl2.congr
    intro b x t ht
    filter_upwards [eventually_eventually_nhds.2 (he b x t ht)] with z hz
    have eqn : uncurry (f b) =ᶠ[𝓝 z] uncurry (g b) := hz
    have hc : ContinuousAt (fun q : ℝ => (z.1,q)) z.2 := by fun_prop
    exact (eqn.comp_tendsto hc).deriv_eq

theorem nearby (h : Ctrl2 j f C) (b : Bool) {x t : ℝ} (ht : tile j x t) :
    ∀ᶠ z in 𝓝 (x,t), DifferentiableAt ℝ (uncurry (f b)) (z.1,z.2) :=
  ((h.smooth b x t ht).eventually (by simp)).mono (fun _ hs => hs.differentiableAt (by norm_num))

theorem add (h : Ctrl2 j f C) (w : Ctrl2 j g D) :
    Ctrl2 j (fun b x t => f b x t + g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).add (w.smooth b x t ht),
    h.ctrl0.add w.ctrl0,?_,?_⟩
  · apply (h.ctrl1.add w.ctrl1).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d1_has hf).add (d1_has hg)).deriv.symm
  · apply (h.ctrl2.add w.ctrl2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d2_has hf).add (d2_has hg)).deriv.symm

theorem sub (h : Ctrl2 j f C) (w : Ctrl2 j g D) :
    Ctrl2 j (fun b x t => f b x t - g b x t) (C+D) := by
  refine ⟨fun b x t ht => (h.smooth b x t ht).sub (w.smooth b x t ht),
    h.ctrl0.sub w.ctrl0,?_,?_⟩
  · apply (h.ctrl1.sub w.ctrl1).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d1_has hf).sub (d1_has hg)).deriv.symm
  · apply (h.ctrl2.sub w.ctrl2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d2_has hf).sub (d2_has hg)).deriv.symm

theorem mul (h : Ctrl2 j f C) (w : Ctrl2 j g D) :
    Ctrl2 j (fun b x t => f b x t * g b x t) (8*C*D) := by
  have h1 : 4*C*D ≤ 8*C*D := by linarith only [mul_nonneg h.ctrl0.val.nonneg w.ctrl0.val.nonneg]
  have h2 : 4*C*D + 4*C*D ≤ 8*C*D := le_of_eq (by ring)
  refine ⟨fun b x t ht => (h.smooth b x t ht).mul (w.smooth b x t ht),
    (h.ctrl0.mul w.ctrl0).mono h1,?_,?_⟩
  · apply (((h.ctrl1.mul w.ctrl0).add (h.ctrl0.mul w.ctrl1)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d1_has hf).mul (d1_has hg)).deriv.symm
  · apply (((h.ctrl2.mul w.ctrl0).add (h.ctrl0.mul w.ctrl2)).mono h2).congr
    intro b x t ht
    filter_upwards [h.nearby b ht,w.nearby b ht] with z hf hg
    exact ((d2_has hf).mul (d2_has hg)).deriv.symm

theorem sq (h : Ctrl2 j f C) : Ctrl2 j (fun b x t => (f b x t)^2) (8*C*C) := by
  simpa only [pow_two] using h.mul h

end Ctrl2
end
end Annular75
