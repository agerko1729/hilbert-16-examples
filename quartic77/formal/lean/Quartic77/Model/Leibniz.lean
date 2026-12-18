import Quartic75.VariationIntegral
import Quartic77.Model.Partials

/-!
# Leibniz rule along a moving interval

Adapted from Quartic75.Late.LLLeibniz.

Only a neighborhood of the swept interval needs to be regular.
We change to a fixed interval, differentiate there, and integrate
the total derivative in the interval coordinate.
-/

namespace Quartic77
open Set Filter MeasureTheory Function
open Cap77 (d1 d2)
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Leibniz
open Quartic75.Variation (vertical cylinder slice_integral_deriv)

def integral (a b : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∫ t in a x..b x, f x t

structure Regular (a b : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) : Prop where
  left : ContDiffAt ℝ 1 a x
  right : ContDiffAt ℝ 1 b x
  order : a x ≤ b x
  smooth : ∀ t ∈ Icc (a x) (b x), ContDiffAt ℝ 1 (uncurry f) (x,t)

private def line (a b : ℝ → ℝ) (x t : ℝ) := (b x-a x)*t + a x
private def pull (a b : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  (b p.2 - a p.2) * f p.2 (line a b p.2 p.1)

variable {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x t : ℝ}

private lemma line_mem (hab : a x ≤ b x) (ht : t ∈ Icc (0:ℝ) 1) :
    line a b x t ∈ Icc (a x) (b x) := by
  unfold line
  constructor <;> nlinarith only [hab,ht.1,ht.2]

private lemma eq_pull : integral a b f x = ∫ t in (0:ℝ)..1, pull a b f (t,x) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) (f x) (b x-a x) (a x)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at h
  dsimp only [integral,pull,line]
  rw [intervalIntegral.integral_const_mul,h]

private lemma smooth_pull (h : Regular a b f x) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (pull a b f) (t,x) := by
  have ha : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => a p.2) (t,x) := h.left.comp (t,x) contDiffAt_snd
  have hb : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => b p.2) (t,x) := h.right.comp (t,x) contDiffAt_snd
  have hg : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.2,line a b p.2 p.1)) (t,x) :=
    contDiffAt_snd.prodMk (((hb.sub ha).mul contDiffAt_fst).add ha)
  exact (hb.sub ha).mul ((h.smooth _ (line_mem h.order ht)).comp (f := fun p : ℝ × ℝ =>
    (p.2,line a b p.2 p.1)) (t,x) hg)

private lemma dir (h : Regular a b f x) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => line (deriv a) (deriv b) x u * f x (line a b x u))
      (fderiv ℝ (pull a b f) (t,x) vertical - pull a b (d1 f) (t,x)) t := by
  have hf := (h.smooth _ (line_mem h.order ht)).differentiableAt_one
  have ha := h.left.differentiableAt_one.hasDerivAt
  have hb := h.right.differentiableAt_one.hasDerivAt
  have hl : HasDerivAt (fun z => line a b z t) (line (deriv a) (deriv b) x t) x :=
    ((hb.sub ha).mul_const t).add ha
  have hd := (hb.sub ha).mul (Cap77.along (x := fun z => z) (y := fun z => line a b z t)
    hf (hasDerivAt_id' x) hl)
  have hv : HasDerivAt (fun z => pull a b f (t,z))
      (fderiv ℝ (pull a b f) (t,x) vertical) x :=
    (smooth_pull h ht).differentiableAt_one.hasFDerivAt.comp_hasDerivAt
      x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  rw [hv.unique hd]
  have hl' (a b : ℝ → ℝ) : HasDerivAt (line a b x) (b x-a x) t := by
    apply (((hasDerivAt_id' t).const_mul (b x-a x)).add_const (a x)).congr_deriv
    rw [mul_one]
  apply ((hl' (deriv a) (deriv b)).mul ((Cap77.d2_has hf).comp t (hl' a b))).congr_deriv
  simp only [pull,Pi.sub_apply,Function.comp_apply]
  ring

private lemma partial_cont {t : ℝ} (h : ContDiffAt ℝ 1 (uncurry f) (x,t)) :
    ContinuousAt (uncurry (d1 f)) (x,t) := by
  have hd : ContinuousAt (fun p => fderiv ℝ (uncurry f) p (1,0)) (x,t) :=
    (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp
  exact Cap77.d1_eq hp.differentiableAt_one

private lemma equation (h : Regular a b f x) :
    (∫ t in (0:ℝ)..1, fderiv ℝ (pull a b f) (t,x) vertical) =
      deriv b x * f x (b x) - deriv a x * f x (a x) + integral a b (d1 f) x := by
  have hi : IntervalIntegrable (fun t => fderiv ℝ (pull a b f) (t,x) vertical) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    have hc := Quartic75.Variation.partial_continuous (smooth_pull h ht) vertical
    exact (hc.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
  have hj : IntervalIntegrable (fun t => pull a b (d1 f) (t,x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    have hc := partial_cont (h.smooth _ (line_mem h.order ht))
    have hd : ContinuousAt (fun s => (x, line a b x s)) t := by unfold line; fun_prop
    exact (continuousAt_const.mul (hc.comp_of_eq hd rfl)).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => dir h (show t ∈ Icc (0:ℝ) 1 from (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)) ▸ ht))
    (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, ← eq_pull] at e
  simp only [line,mul_zero,mul_one,zero_add,sub_add_cancel] at e
  exact sub_eq_iff_eq_add.mp e

/-- No uniform size or regularity away from the moving interval is needed. -/
theorem hasDerivAt (h : ∀ᶠ y in 𝓝 x, Regular a b f y) :
    HasDerivAt (integral a b f)
      (deriv b x * f x (b x) - deriv a x * f x (a x) + integral a b (d1 f) x) x := by
  obtain ⟨l,r,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨u,hl,hu⟩ := exists_between hx.1
  obtain ⟨v,hv,hr⟩ := exists_between hx.2
  have hc : ∀ p ∈ cylinder u v, ContDiffAt ℝ 1 (pull a b f) p := by
    rintro ⟨t,y⟩ ht
    exact smooth_pull (hs ⟨hl.trans_le ht.2.1,ht.2.2.trans_lt hr⟩) ht.1
  have hd := slice_integral_deriv hc ⟨hu,hv⟩
  rw [equation h.self_of_nhds] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun _ => eq_pull))

lemma smooth_of_twice {g : ℝ → ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (deriv g) y) :
    ContDiffAt ℝ 1 g x := by
  obtain ⟨l,r,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
  have hc : ContDiffOn ℝ 1 g (Ioo l r) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun y hy => (hs hy).1.differentiableWithinAt,?_⟩
    have h : ContinuousOn (deriv g) (Ioo l r) := fun _ hy => (hs hy).2.continuousAt.continuousWithinAt
    exact h.congr (fun _ hy => (hs hy).1.hasDerivAt.hasDerivWithinAt.derivWithin
      (isOpen_Ioo.uniqueDiffOn _ hy))
  exact hc.contDiffAt (isOpen_Ioo.mem_nhds hx)

/-- The contribution from one moving endpoint to the second derivative. -/
def boundary (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :=
  deriv (deriv a) x * f x (a x) + 2*deriv a x * d1 f x (a x) + (deriv a x)^2 * d2 f x (a x)

private lemma boundary_deriv (ha : ContDiffAt ℝ 1 a x) (ha' : DifferentiableAt ℝ (deriv a) x)
    (hf : ContDiffAt ℝ 1 (uncurry f) (x,a x)) :
    HasDerivAt (fun t => deriv a t * f t (a t))
      (boundary a f x - deriv a x * d1 f x (a x)) x := by
  have he := Cap77.along (x := fun z => z) (y := a) hf.differentiableAt_one
    (hasDerivAt_id' x) ha.differentiableAt_one.hasDerivAt
  apply (ha'.hasDerivAt.mul he).congr_deriv
  unfold boundary
  ring

/-- Both first-partial contributions from each endpoint are retained. -/
theorem second (h : ∀ᶠ y in 𝓝 x, Regular a b f y)
    (h' : ∀ᶠ y in 𝓝 x, Regular a b (d1 f) y)
    (ha : DifferentiableAt ℝ (deriv a) x) (hb : DifferentiableAt ℝ (deriv b) x) :
    HasDerivAt (deriv (integral a b f))
      (boundary b f x - boundary a f x + integral a b (d1 (d1 f)) x) x := by
  have h₀ := h.self_of_nhds
  have h₁ := boundary_deriv h₀.left ha (h₀.smooth _ ⟨le_rfl,h₀.order⟩)
  have h₂ := boundary_deriv h₀.right hb (h₀.smooth _ ⟨h₀.order,le_rfl⟩)
  have hd := (h₂.sub h₁).add (hasDerivAt h')
  have he : deriv (integral a b f) =ᶠ[𝓝 x]
      fun t => deriv b t * f t (b t) - deriv a t * f t (a t) + integral a b (d1 f) t := by
    filter_upwards [eventually_eventually_nhds.mpr h] with z hz
    exact (hasDerivAt hz).deriv
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  ring

end Leibniz

end
end Quartic77
