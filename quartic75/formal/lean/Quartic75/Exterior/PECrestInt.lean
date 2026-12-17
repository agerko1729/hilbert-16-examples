import Quartic75.Exterior.PECrestJet
import Quartic75.Exterior.PKFixed

/-! # Differentiating the regularized crest on the open unit interval -/
namespace PeakEarly.Crest
open Function Filter Set MeasureTheory
open PKChord.Arc (fixed fixed_bound)
open Cap75 (d1)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "I" => Ioo (0:ℝ) 1

section
variable {l s : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ}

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

private theorem fixed_der (ht : l ∈ band)
    (hf : ∀ x, x ∈ band → ∀ s ∈ I, ContDiffAt ℝ 1 (uncurry f) (x,s))
    (h0 : ∀ s ∈ I, |f l s| ≤ C)
    (h1 : ∀ x, x ∈ band → ∀ s ∈ I, |d1 f x s| ≤ C) :
    HasDerivAt (fixed f) (fixed (d1 f) l) l := by
  have he : ∀ᶠ x in 𝓝 l, x ∈ band := isOpen_Ioo.mem_nhds ht
  have hm x (h : x ∈ band) := measurable (fun s hs => (hf x h s hs).continuousAt)
  have hm' := measurable (fun s hs => partial_cont (hf l ht s hs))
  have ha : ∀ᵐ s ∂(volume.restrict I), s ∈ I := ae_restrict_mem measurableSet_Ioo
  have hc : Integrable (fun _ : ℝ => C) (volume.restrict I) := integrableOn_const (by simp)
  have hi := hc.mono' (hm l ht) (ha.mono (fun s hs => h0 s hs))
  have hb : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ band, ‖d1 f x s‖ ≤ C :=
    ha.mono fun s hs x hx => h1 x hx s hs
  have hd : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ band,
      HasDerivAt (fun z => f z s) (d1 f x s) x :=
    ha.mono fun s hs x hx => Cap75.d1_has (hf x hx s hs).differentiableAt_one
  rw [open_integral,open_integral]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=band) he (he.mono hm) hi hm' hb hc hd).2

end

variable {x : ℝ}

theorem der (hx : x ∈ band) : HasDerivAt J (∫ s in (0:ℝ)..1, d1 f x s) x :=
  fixed_der hx (fun _ h _ hs => (smooth h hs).of_le (by norm_num))
    (fun _ hs => (jet hx hs).val) (fun _ h _ hs => (jet h hs).step.first)

theorem der2_has (hx : x ∈ band) :
    HasDerivAt (deriv J) (fixed (d1 (d1 f)) x) x := by
  have he : deriv J =ᶠ[𝓝 x] fixed (d1 f) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (der hy).deriv
  exact (fixed_der hx (fun _ h _ hs => Cap75.d1_smooth (smooth h hs))
    (fun _ hs => (jet hx hs).step.first) (fun _ h _ hs => (jet h hs).second)).congr_of_eventuallyEq he

theorem der2 (hx : x ∈ band) : DifferentiableAt ℝ (deriv J) x :=
  (der2_has hx).differentiableAt

theorem der_bound (hx : x ∈ band) : |deriv J x| ≤ 10^40 := by
  rw [(der hx).deriv]
  exact fixed_bound (f:=d1 f) (fun _ hs => (jet hx hs).step.first)

theorem der2_bound (hx : x ∈ band) : |deriv (deriv J) x| ≤ 10^40 := by
  rw [(der2_has hx).deriv]
  exact fixed_bound (fun _ hs => (jet hx hs).second)

#print axioms der
#print axioms der2_bound
end
end PeakEarly.Crest
