import Quartic75.Exterior.PKArcSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation on the open interval between the turns

The two boundary points have measure zero. Interior smoothness and
constant majorants therefore suffice for differentiation twice.
-/
namespace PKChord.Arc
open Function Filter Set MeasureTheory
open scoped Topology
open Cap75 (d1)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ}
local notation "I" => Ioo (0:ℝ) 1

def fixed (f : ℝ → ℝ → ℝ) (l : ℝ) := ∫ s in (0:ℝ)..1, f l s

private lemma open_integral (f : ℝ → ℝ → ℝ) :
    fixed f = fun x => ∫ s in I, f x s := by
  funext x
  rw [fixed,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

private lemma measurable (h : ∀ s ∈ I, ContinuousAt (uncurry f) (l,s)) :
    AEStronglyMeasurable (f l) (volume.restrict I) := by
  have hc : ContinuousOn (f l) I := by
    intro s hs
    exact ((h s hs).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

private lemma partial_cont (h : ContDiffAt ℝ 1 (uncurry f) (l,s)) :
    ContinuousAt (uncurry (d1 f)) (l,s) := by
  have hd : ContinuousAt (fun p => fderiv ℝ (uncurry f) p (1,0)) (l,s) :=
    (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp
  exact Cap75.d1_eq hp.differentiableAt_one

theorem fixed_der (ht : Good l)
    (hf : ∀ x, Good x → ∀ s ∈ I, ContDiffAt ℝ 1 (uncurry f) (x,s))
    (h0 : ∀ s ∈ I, |f l s| ≤ C)
    (h1 : ∀ x, Good x → ∀ s ∈ I, |d1 f x s| ≤ C) :
    HasDerivAt (fixed f) (fixed (d1 f) l) l := by
  have hm x (h : Good x) := measurable (fun s hs => (hf x h s hs).continuousAt)
  have hm' := measurable (fun s hs => partial_cont (hf l ht s hs))
  have ha : ∀ᵐ s ∂(volume.restrict I), s ∈ I := ae_restrict_mem measurableSet_Ioo
  have hc : Integrable (fun _ : ℝ => C) (volume.restrict I) := integrableOn_const (by simp)
  have hi := hc.mono' (hm l ht) (ha.mono (fun s hs => h0 s hs))
  have hb : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ {x | Good x}, ‖d1 f x s‖ ≤ C :=
    ha.mono fun s hs x hx => h1 x hx s hs
  have hd : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ {x | Good x},
      HasDerivAt (fun z => f z s) (d1 f x s) x :=
    ha.mono fun s hs x hx => Cap75.d1_has (hf x hx s hs).differentiableAt_one
  rw [open_integral,open_integral]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:={x | Good x}) ht.eventually (ht.eventually.mono hm) hi hm' hb hc hd).2

theorem fixed_bound (h : ∀ s ∈ I, |f l s| ≤ C) : |fixed f l| ≤ C := by
  rw [open_integral]
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=I) (f:=f l)
    (by simp) (fun s hs => h s hs)
  simpa [measureReal_def] using hb

end
end PKChord.Arc
