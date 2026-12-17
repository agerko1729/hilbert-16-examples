import Quartic75.Dynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical time for an oriented regular path

We extend the time density constantly across both ends before taking
its primitive. The inverse then has an ordinary two-sided derivative
even at the endpoints. No upper bound on travel time is needed.
-/

namespace Cap75.Physical
open Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section

private theorem inverse_derivative {f : ℝ → ℝ} (hi : Function.Injective f)
    {s d : ℝ} (hf : HasStrictDerivAt f d s) (hd : d ≠ 0) :
    HasDerivAt (Function.invFun f) d⁻¹ (f s) := by
  have he := hf.eventually_right_inverse hd
  apply (hf.to_localInverse hd).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [he] with u hu
  exact (congrArg (Function.invFun f) hu.symm).trans (Function.leftInverse_invFun hi _)

variable {v : Plane → Plane} {D : ℝ} {p : ℝ → Plane} {l : ℝ → ℝ}

/-- A forward parametrization gives a physical solution segment with
the same two marks and exactly the same image of the open interval. -/
theorem segment_pos (hD : 0 < D) (hl : ContinuousOn l (Icc 0 D))
    (hp : ∀ s ∈ Icc 0 D, 0 < l s)
    (hd : ∀ s ∈ Icc 0 D, HasDerivAt p (l s • v (p s)) s) :
    ∃ c : Segment v, c.path 0 = p 0 ∧ c.path c.T = p D ∧
      c.path '' Ioo 0 c.T = p '' Ioo 0 D := by
  let e (s : ℝ) := min D (max 0 s)
  have ec : Continuous e := continuous_const.min (continuous_const.max continuous_id)
  have em (s : ℝ) : e s ∈ Icc 0 D :=
    ⟨le_min hD.le (le_max_left _ _), min_le_left _ _⟩
  have ee {s : ℝ} (hs : s ∈ Icc 0 D) : e s = s := by
    simp only [e, max_eq_right hs.1, min_eq_right hs.2]
  have lc : Continuous (l ∘ e) := hl.comp_continuous ec em
  let f (s : ℝ) := ∫ u in (0:ℝ)..s, l (e u)
  have fd (s : ℝ) : HasStrictDerivAt f (l (e s)) s :=
    lc.integral_hasStrictDerivAt 0 s
  have fm : StrictMono f := strictMono_of_deriv_pos fun s => by
    rw [(fd s).hasDerivAt.deriv]
    exact hp _ (em s)
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun s => (fd s).hasDerivAt.continuousAt
  have f0 : f 0 = 0 := by simp [f]
  have fD : 0 < f D := by simpa only [f0] using fm hD
  let z := p ∘ Function.invFun f
  have ze (s : ℝ) : z (f s) = p s := congrArg p (Function.leftInverse_invFun fm.injective s)
  have hd' (t : ℝ) (ht : t ∈ Icc 0 (f D)) : HasDerivAt z (v (z t)) t := by
    have ht' : t ∈ Icc (f 0) (f D) := by simpa only [f0]
    obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc hD.le fc.continuousOn ht'
    have hf := inverse_derivative fm.injective (fd s) (hp _ (em s)).ne'
    rw [ee hs] at hf
    have hz := (hd s hs).scomp_of_eq (f s) hf (Function.leftInverse_invFun fm.injective s).symm
    rw [ze]
    simpa only [smul_smul, inv_mul_cancel₀ (hp s hs).ne', one_smul] using hz
  let c : Segment v := ⟨f D, fD, z, hd'⟩
  refine ⟨c, ?_, ze D, ?_⟩
  · simpa only [f0] using ze 0
  · change z '' Ioo 0 (f D) = p '' Ioo 0 D
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      have ht' : t ∈ Ioo (f 0) (f D) := by simpa only [f0]
      obtain ⟨s,hs,rfl⟩ := intermediate_value_Ioo hD.le fc.continuousOn ht'
      exact ⟨s,hs,(ze _).symm⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨f s,⟨by simpa only [f0] using fm hs.1, fm hs.2⟩,ze _⟩

/-- Negative physical speed reverses the order of the marks. -/
theorem segment_neg (hD : 0 < D) (hl : ContinuousOn l (Icc 0 D))
    (hp : ∀ s ∈ Icc 0 D, l s < 0)
    (hd : ∀ s ∈ Icc 0 D, HasDerivAt p (l s • v (p s)) s) :
    ∃ c : Segment v, c.path 0 = p D ∧ c.path c.T = p 0 ∧
      c.path '' Ioo 0 c.T = p '' Ioo 0 D := by
  have hm : MapsTo (fun s => D-s) (Icc 0 D) (Icc 0 D) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hm' : MapsTo (fun s => D-s) (Ioo 0 D) (Ioo 0 D) :=
    fun _ hs => ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
  let q (s : ℝ) := p (D-s)
  let b (s : ℝ) := -l (D-s)
  have hc : ContinuousOn b (Icc 0 D) :=
    (hl.comp (continuous_const.sub continuous_id).continuousOn hm).neg
  have hs (s : ℝ) (h : s ∈ Icc 0 D) : HasDerivAt q (b s • v (q s)) s := by
    have ht := (hd _ (hm h)).scomp s ((hasDerivAt_id' s).const_sub D)
    simpa only [q, b, Function.comp_def, smul_smul, neg_one_mul] using ht
  obtain ⟨c,c0,cD,ci⟩ := segment_pos hD hc (fun _ h => neg_pos.mpr (hp _ (hm h))) hs
  refine ⟨c, by simpa only [q,sub_zero] using c0, by simpa only [q,sub_self] using cD, ?_⟩
  rw [ci]
  apply Subset.antisymm
  · rintro _ ⟨s,h,rfl⟩
    exact ⟨D-s,hm' h,rfl⟩
  · rintro _ ⟨s,h,rfl⟩
    exact ⟨D-s,hm' h,by simp [q]⟩

#print axioms segment_neg

end
end Cap75.Physical
