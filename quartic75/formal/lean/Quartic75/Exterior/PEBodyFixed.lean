import Quartic75.Exterior.PEContactDeriv
import Quartic75.Late.LLArcJet
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation on the open interval under affine or quadratic substitution

The two boundary points have measure zero. Interior smoothness and
constant majorants therefore suffice for differentiation twice.
-/
namespace PeakEarly.Body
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

open LateChord.ArcSize

/-- The derivatives on the open interval determine the height derivatives
    of the integral. The function need not be smooth at either endpoint. -/
theorem fixed_jet (ht : Good l)
    (hf : ∀ x, Good x → ∀ s ∈ I, ContDiffAt ℝ 2 (uncurry f) (x,s))
    (hj : ∀ x, Good x → ∀ s ∈ I, Jet (fun t => f t s) x C C C) : Jet (fixed f) l C C C := by
  have h1 x (h : Good x) : HasDerivAt (fixed f) (fixed (d1 f) x) x :=
    fixed_der h (fun z hz s hs => (hf z hz s hs).of_le (by norm_num))
      (fun s hs => (hj x h s hs).val) (fun z hz s hs => (hj z hz s hs).step.first)
  have h2 : HasDerivAt (fixed (d1 f)) (fixed (d1 (d1 f)) l) l :=
    fixed_der ht (fun z hz s hs => Cap75.d1_smooth (hf z hz s hs))
      (fun s hs => (hj l ht s hs).step.first) (fun z hz s hs => (hj z hz s hs).second)
  exact ⟨fixed_bound (fun s hs => (hj l ht s hs).val),_,
    ⟨fixed_bound (fun s hs => (hj l ht s hs).step.first),_,
      fixed_bound (fun s hs => (hj l ht s hs).second),h2⟩,ht.eventually.mono h1⟩

end
end PeakEarly.Body
