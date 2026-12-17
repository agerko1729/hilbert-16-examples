import Quartic75.Full.FOData

/-! # Uniform estimates in the height variable on the full oval strip -/
namespace Full75
open Function Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

structure Ctrl (f : Bool → ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ∀ b t h, h ∈ strip → ContDiffAt ℝ 1 (uncurry (f b)) (t,h)
  size : ∀ b t h, h ∈ strip → |f b t h| ≤ C
  slope : ∀ b t h, h ∈ strip → |d2 (f b) t h| ≤ C
  close : ∀ t x y, x ∈ strip → y ∈ strip → |x-y| ≤ tiny → |f true t x-f false t y| ≤ C*tiny
  closeSlope : ∀ t x y, x ∈ strip → y ∈ strip → |x-y| ≤ tiny →
    |d2 (f true) t x-d2 (f false) t y| ≤ C*tiny

namespace Ctrl
open Cap75 (Twin PairBound)
variable {f g : Bool → ℝ → ℝ → ℝ} {C D k x y : ℝ}

theorem deriv2 (h : Ctrl f C) (b : Bool) (t : ℝ) (hx : x ∈ strip) :
    HasDerivAt (f b t) (d2 (f b) t x) x :=
  d2_has (h.smooth b t x hx).differentiableAt_one

theorem twin (h : Ctrl f C) (t : ℝ) (hx : x ∈ strip) (hy : y ∈ strip) (he : |x-y| ≤ tiny) :
    Twin tiny C (fun b => f b t) x y :=
  ⟨(h.deriv2 true t hx).differentiableAt,(h.deriv2 false t hy).differentiableAt,
    ⟨h.size _ _ _ hx,h.size _ _ _ hy,h.close t x y hx hy he⟩,
    ⟨h.slope _ _ _ hx,h.slope _ _ _ hy,h.closeSlope t x y hx hy he⟩⟩

theorem of_twin (hs : ∀ b t x, x ∈ strip → ContDiffAt ℝ 1 (uncurry (f b)) (t,x))
    (h : ∀ t x y, x ∈ strip → y ∈ strip → |x-y| ≤ tiny → Twin tiny C (fun b => f b t) x y) :
    Ctrl f C := by
  have hh t x (hx : x ∈ strip) := h t x x hx hx (by simpa using tiny_pos.le)
  refine ⟨hs,?_,?_,fun t x y hx hy he => (h t x y hx hy he).val.close,
    fun t x y hx hy he => (h t x y hx hy he).der.close⟩
  · intro b t x hx
    cases b
    · exact (hh t x hx).val.right
    · exact (hh t x hx).val.left
  · intro b t x hx
    cases b
    · exact (hh t x hx).der.right
    · exact (hh t x hx).der.left

theorem congr (h : Ctrl f C) (he : ∀ b t x, x ∈ strip → f b t x = g b t x) : Ctrl g C := by
  have hf b t x (hx : x ∈ strip) : uncurry (g b) =ᶠ[𝓝 (t,x)] uncurry (f b) :=
    ((show ContinuousAt Prod.snd (t,x) from continuousAt_snd).eventually
      (show strip ∈ 𝓝 x from isOpen_Ioo.mem_nhds hx)).mono (fun p hp => (he b p.1 p.2 hp).symm)
  have hv b t x (hx : x ∈ strip) : g b t =ᶠ[𝓝 x] f b t :=
    (isOpen_Ioo.eventually_mem hx).mono (fun y hy => (he b t y hy).symm)
  exact of_twin (fun b t x hx => (h.smooth b t x hx).congr_of_eventuallyEq (hf b t x hx))
    (fun t x y hx hy he' => (h.twin t hx hy he').congr (hv true t x hx) (hv false t y hy))

theorem mono (h : Ctrl f C) (hd : C ≤ D) : Ctrl f D :=
  of_twin h.smooth fun t _ _ hx hy he => (h.twin t hx hy he).mono tiny_pos.le hd

theorem const {a : ℝ} (ha : |a| ≤ C) : Ctrl (fun _ _ _ => a) C :=
  of_twin (fun _ _ _ _ => contDiffAt_const) (fun _ _ _ _ _ _ => Twin.const tiny_pos.le ha)

theorem add (h : Ctrl f C) (hg : Ctrl g D) : Ctrl (fun b t x => f b t x+g b t x) (C+D) :=
  of_twin (fun b t x hx => (h.smooth b t x hx).add (hg.smooth b t x hx))
    (fun t _ _ hx hy he => (h.twin t hx hy he).add (hg.twin t hx hy he))

theorem sub (h : Ctrl f C) (hg : Ctrl g D) : Ctrl (fun b t x => f b t x-g b t x) (C+D) :=
  of_twin (fun b t x hx => (h.smooth b t x hx).sub (hg.smooth b t x hx))
    (fun t _ _ hx hy he => (h.twin t hx hy he).sub (hg.twin t hx hy he))

theorem neg (h : Ctrl f C) : Ctrl (fun b t x => -f b t x) C :=
  of_twin (fun b t x hx => (h.smooth b t x hx).neg) (fun t _ _ hx hy he => (h.twin t hx hy he).neg)

theorem mul (h : Ctrl f C) (hg : Ctrl g D) : Ctrl (fun b t x => f b t x*g b t x) (4*C*D) :=
  of_twin (fun b t x hx => (h.smooth b t x hx).mul (hg.smooth b t x hx))
    (fun t _ _ hx hy he => (h.twin t hx hy he).mul (hg.twin t hx hy he) tiny_pos.le)

theorem sq (h : Ctrl f C) : Ctrl (fun b t x => (f b t x)^2) (4*C*C) := by
  simpa only [pow_two] using h.mul h

theorem inv (h : Ctrl f C) (hk : 0 < k) (hl : ∀ b t x, x ∈ strip → 1/k ≤ f b t x) :
    Ctrl (fun b t x => (f b t x)⁻¹) (4*(k+1)^3*(C+1)^2) := by
  have hp b t x (hx : x ∈ strip) := ((one_div_pos.mpr hk).trans_le (hl b t x hx)).ne'
  refine of_twin (fun b t x hx => (h.smooth b t x hx).inv (hp b t x hx)) ?_
  intro t x y hx hy he
  have hv := h.twin t hx hy he
  have hC := hv.val.nonneg
  have h' : k+k^2*C ≤ 4*(k+1)^3*(C+1)^2 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  exact Twin.of_der ((h.deriv2 true t hx).inv (hp true t x hx))
    ((h.deriv2 false t hy).inv (hp false t y hy))
    ((hv.val.inv tiny_pos.le hk (hl true t x hx) (hl false t y hy)).mono tiny_pos.le h')
    (hv.val.inverseDerivative hv.der tiny_pos.le hk (hl true t x hx) (hl false t y hy))

private lemma near {u : ℝ → ℝ}
    (hd : ∀ x ∈ strip, DifferentiableAt ℝ u x) (hb : ∀ x ∈ strip, |deriv u x| ≤ C)
    (hx : x ∈ strip) (hy : y ∈ strip) (he : |x-y| ≤ tiny) : |u x-u y| ≤ C*tiny := by
  have h : |u x-u y| ≤ C*|x-y| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Ioo _ _) hy hx
  exact h.trans (mul_le_mul_of_nonneg_left he ((abs_nonneg _).trans (hb x hx)))

theorem of_single {u : ℝ → ℝ → ℝ}
    (hs : ∀ t x, x ∈ strip → ContDiffAt ℝ 1 (uncurry u) (t,x))
    (hv : ∀ t x, x ∈ strip → |u t x| ≤ C)
    (hd : ∀ t x, x ∈ strip → |d2 u t x| ≤ C)
    (hd' : ∀ t x, x ∈ strip → DifferentiableAt ℝ (d2 u t) x)
    (hd'' : ∀ t x, x ∈ strip → |d2 (d2 u) t x| ≤ C) : Ctrl (fun _ => u) C :=
  ⟨fun _ => hs,fun _ => hv,fun _ => hd,
    fun t _ _ hx hy he => near (fun x h => (d2_has (hs t x h).differentiableAt_one).differentiableAt)
      (hd t) hx hy he,fun t _ _ hx hy he => near (hd' t) (hd'' t) hx hy he⟩

end Ctrl
end
end Full75
