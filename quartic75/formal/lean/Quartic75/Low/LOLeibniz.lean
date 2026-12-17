import Quartic75.Low.LOBase
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! # The derivative of an oriented integral with a moving endpoint -/

namespace LowChord
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

private def prim (f : ℝ → ℝ → ℝ) (x y : ℝ) := ∫ s in 0..y, f x s

variable {f g : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
  (hd : ∀ x s, HasDerivAt (fun t => f t s) (g x s) x)
include hf hg hd

private theorem prim_der (x y : ℝ) : HasDerivAt (fun t => prim f t y) (prim g x y) x := by
  have hb : IsCompact (Icc (x-1) (x+1) ×ˢ uIcc 0 y) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M,hM⟩ := hb.bddAbove_image hg.norm.continuousOn
  have hs : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=0) (b:=y) (bound:=fun _ => M) (F:=f) (F':=g) hs
    (Eventually.of_forall (fun x => (hf.uncurry_left x).aestronglyMeasurable))
    ((hf.uncurry_left x).intervalIntegrable _ _) (hg.uncurry_left x).aestronglyMeasurable
    (Eventually.of_forall (fun s hs t ht => hM ⟨(t,s),⟨ht,uIoc_subset_uIcc hs⟩,rfl⟩))
    intervalIntegrable_const (Eventually.of_forall (fun s _ t _ => hd t s))
  exact h.2

theorem moving_der {y : ℝ → ℝ} {x v : ℝ} (hy : HasDerivAt y v x) :
    HasDerivAt (fun t => ∫ s in 0..y t, f t s)
      ((∫ s in 0..y x, g x s) + f x (y x)*v) x := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingleton ℝ
  have hc : Continuous L := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous
  have hp : Continuous (uncurry (prim g)) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hg
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜:=ℝ) (u:=(x,y x)) (f:=prim f)
    (f₁:=fun a b => L (prim g a b)) (f₂:=fun a b => L (f a b))
    (Eventually.of_forall (fun p => (prim_der hf hg hd p.1 p.2).hasFDerivAt))
    (Eventually.of_forall (fun p => (integral_der (hf.uncurry_left p.1) p.2).hasFDerivAt))
    (hc.comp hp).continuousAt (hc.comp hf).continuousAt
  apply (h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hy)).congr_deriv
  change 1*(∫ s in 0..y x, g x s) + v*f x (y x) = _
  ring

end
end LowChord

