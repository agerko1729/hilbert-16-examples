import Quartic77.Upper.NullRoot
import Quartic77.Macro.LOLeibniz

/-! Eliminating the first coefficient of a one-form by a primitive in the horizontal coordinate. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

abbrev Loop.first (l : Loop) (t : ℝ) := (l.z t).1
abbrev Loop.second (l : Loop) (t : ℝ) := (l.z t).2

namespace Null
open MeasureTheory
variable {a b c d s : ℝ} {A B D v : ℝ → ℝ → ℝ}

def bar (f : ℝ → ℝ → ℝ) (x y : ℝ) := ∫ r in (0:ℝ)..x, f r y
theorem bar_c (hf : Continuous (uncurry D)) : Continuous (uncurry (bar D)) := by
  have hg : Continuous (uncurry (fun y x => D x y)) := hf.comp (continuous_snd.prodMk continuous_fst)
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous hg).comp
    (continuous_snd.prodMk continuous_fst)
theorem bar_der (hf : Continuous (uncurry D)) (x y : ℝ) :
    HasDerivAt (fun t => bar D t y) (D x y) x := Low77.integral_der (hf.uncurry_right y) x

def diff (a b c d : ℝ) (B D : ℝ → ℝ → ℝ) (x y : ℝ) :=
  extend a b c d B x y - bar (extend a b c d D) x y

namespace Rule
variable (h : Rule a b c d s A B D v)
include h

theorem diff_c : Continuous (uncurry (diff a b c d B D)) :=
  (extension h.ab.le h.cd.le h.cB).sub (bar_c (extension h.ab.le h.cd.le h.cD))

theorem diff_up {y : ℝ} (hy : y ∈ Icc c d) :
    StrictMonoOn (fun x => s*diff a b c d B D x y) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_const.mul (h.diff_c.uncurry_right y)).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨w,hw,hs⟩ := h.curl x hx y hy
  have he : (fun t => extend a b c d B t y) =ᶠ[𝓝 x] (fun t => B t y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    rw [extend,clip_eq ht,clip_eq hy]
  have hd := bar_der (extension h.ab.le h.cd.le h.cD) x y
  have hu : HasDerivAt (fun x => s*diff a b c d B D x y)
      (s*(w-extend a b c d D x y)) x :=
    ((hw.congr_of_eventuallyEq he).sub hd).const_mul s
  change 0 < deriv (fun x => s*diff a b c d B D x y) x
  rw [hu.deriv,extend,clip_eq (Ioo_subset_Icc_self hx),clip_eq hy]
  exact hs

theorem traverse (l : Loop)
    (hx : ∀ t, l.first t ∈ Ioo a b) (hy : ∀ t, l.second t ∈ Icc c d) (t : ℝ) :
    HasDerivAt (fun u => bar (extend a b c d A) (l.first u) (l.second u))
      (A (l.first t) (l.second t)*(l.V t).1 + bar (extend a b c d D) (l.first t) (l.second t)*(l.V t).2) t := by
  let f := fun t x => extend a b c d A x (l.second t)
  let g := fun t x => extend a b c d D x (l.second t)*(l.V t).2
  have hc : Continuous (fun p : ℝ × ℝ => (p.2,l.second p.1)) :=
    continuous_snd.prodMk (l.continuous.snd.comp continuous_fst)
  have hf : Continuous (uncurry f) := (extension h.ab.le h.cd.le h.cA).comp hc
  have hg : Continuous (uncurry g) :=
    ((extension h.ab.le h.cd.le h.cD).comp hc).mul (l.cont.snd.comp continuous_fst)
  have hd (t r : ℝ) : HasDerivAt (fun u => f u r) (g t r) t := by
    have he (u : ℝ) : f u r = A (clip a b r) (l.second u) := by simp only [f,extend,clip_eq (hy u)]
    simp_rw [he]
    simp only [g,extend,clip_eq (hy t)]
    exact (h.dA _ (clip_in h.ab.le r) _ (hy t)).comp t (second_der (l.der t))
  apply (Low77.moving_der hf hg hd (first_der (l.der t))).congr_deriv
  change (∫ r in (0:ℝ)..l.first t, extend a b c d D r (l.second t)*(l.V t).2) +
    extend a b c d A (l.first t) (l.second t)*(l.V t).1 = _
  rw [intervalIntegral.integral_mul_const,show extend a b c d A (l.first t) (l.second t) = _ from
    congrArg₂ A (clip_eq (Ioo_subset_Icc_self (hx t))) (clip_eq (hy t)), add_comm]
  rfl
end Rule
end Null

end
end Quartic77.Upper
