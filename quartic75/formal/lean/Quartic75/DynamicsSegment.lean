import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card

/-!
# Planar ODE segments and returns

The field is only assumed locally Lipschitz. Completeness of its flow is
unnecessary. The extension and uniqueness arguments adapt those in
`FourCyclesLean/FourCycles/FirstHit.lean`. The closed-orbit and isolation
definitions follow `FourCyclesLean/FourCycles/Statement.lean`.
-/

namespace Quartic75.Dynamics

open Set Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

def Solution (v : Plane → Plane) (z : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt z (v (z t)) t

/-- A periodic orbit is an image in the plane. Reparametrizations count only once. -/
def PeriodicOrbit (v : Plane → Plane) (Γ : Set Plane) : Prop :=
  ∃ z : ℝ → Plane, Solution v z ∧ (∃ s t, z s ≠ z t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧ range z = Γ

/-- An open neighbourhood of the image meets no other periodic orbit. -/
def cycles (v : Plane → Plane) : Set (Set Plane) :=
  {Γ | PeriodicOrbit v Γ ∧ ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧
    ∀ Γ', PeriodicOrbit v Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ}

/-- A forward solution segment of positive duration, missing S at interior times. -/
def FirstHit (v : Plane → Plane) (S : Set Plane) (x y : Plane) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ z : ℝ → Plane, z 0 = x ∧ z T = y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (v (z t)) t) ∧ (∀ t ∈ Ioo 0 T, z t ∉ S)

variable {v : Plane → Plane} {f g : ℝ → Plane} {a b : ℝ}

private theorem lipschitz_segments (hv : LocallyLipschitz v) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    ∃ K, LipschitzOnWith K v (f '' Icc a b ∪ g '' Icc a b) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hf).union (isCompact_Icc.image_of_continuousOn hg))
    hv.locallyLipschitzOn

theorem segment_unique (hv : LocallyLipschitz v) (hf : ∀ t ∈ Icc a b, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (v (g t)) t) (h : f a = g a) :
    EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := lipschitz_segments hv cf cg
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v)
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

theorem segment_unique_left (hv : LocallyLipschitz v) (hf : ∀ t ∈ Icc a b, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (v (g t)) t) (h : f b = g b) :
    EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := lipschitz_segments hv cf cg
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => v)
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩) h

theorem Solution.shift (hf : Solution v f) (s : ℝ) : Solution v (fun t => f (t + s)) :=
  fun t => (hf (t + s)).comp_add_const t s

theorem Solution.unique (hv : LocallyLipschitz v) (hf : Solution v f) (hg : Solution v g) (h : f a = g a) : f = g := by
  funext t
  rcases le_total a t with ht | ht
  · exact segment_unique hv (fun s _ => hf s) (fun s _ => hg s) h ⟨ht, le_rfl⟩
  · exact segment_unique_left hv (fun s _ => hf s) (fun s _ => hg s) h ⟨le_rfl, ht⟩

theorem PeriodicOrbit.eq_of_mem (hv : LocallyLipschitz v) {Γ Γ' : Set Plane} {x : Plane} (hΓ : PeriodicOrbit v Γ)
    (hΓ' : PeriodicOrbit v Γ') (hx : x ∈ Γ) (hx' : x ∈ Γ') : Γ = Γ' := by
  obtain ⟨f, hf, _, _, rfl⟩ := hΓ
  obtain ⟨g, hg, _, _, rfl⟩ := hΓ'
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  have he := (hf.shift a).unique hv (hg.shift b) (a := 0) (by simp [ha, hb])
  have hr (k : ℝ → Plane) (s : ℝ) : range (fun t => k (t + s)) = range k := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact mem_range_self _
    · rintro ⟨t, rfl⟩; exact ⟨t - s, by simp⟩
  rw [← hr f a, ← hr g b, he]

variable {S : Set Plane} {x y z : Plane}

theorem FirstHit.mem_orbit (hv : LocallyLipschitz v) {Γ : Set Plane} (h : FirstHit v S x y) (hΓ : PeriodicOrbit v Γ)
    (hx : x ∈ Γ) : y ∈ Γ := by
  obtain ⟨f, hf, _, _, rfl⟩ := hΓ
  obtain ⟨s, hs⟩ := hx
  obtain ⟨T, ht, g, h₀, hT, hg, _⟩ := h
  have he := segment_unique hv hg (fun t _ => hf.shift s t) (by simp [hs, h₀])
  exact ⟨T+s, (he (right_mem_Icc.mpr ht.le)).symm.trans hT⟩

/-- Extend a closed solution segment by its period. At the seam the two
derivatives match because the equation is autonomous. -/
theorem extend_closed {T : ℝ} (hT : 0 < T) (he : f T = f 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (v (f t)) t) :
    ∃ g : ℝ → Plane, Solution v g ∧ Function.Periodic g T ∧
      EqOn g f (Icc 0 T) ∧ range g = f '' Ico 0 T := by
  let g (t : ℝ) := f (toIcoMod hT 0 t)
  have hp : Function.Periodic g T := fun t => congrArg f (toIcoMod_add_right hT 0 t)
  have hc : EqOn g f (Ico 0 T) := by
    intro t ht
    exact congrArg f ((toIcoMod_eq_self hT).mpr (by simpa using ht))
  have h₀ := hc (left_mem_Ico.mpr hT)
  have hcc : EqOn g f (Icc 0 T) := by
    intro t ht
    rcases ht.2.lt_or_eq with hh | rfl
    · exact hc ⟨ht.1, hh⟩
    · simpa [he, h₀] using hp 0
  have hright (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt g (v (g t)) (Icc 0 T) t := by
    rw [hcc ht]
    exact (hf t ht).hasDerivWithinAt.congr_of_mem (fun _ hu => hcc hu) ht
  have hleft : HasDerivWithinAt g (v (g 0)) (Icc (-T) 0) 0 := by
    have hg : HasDerivAt (fun t => f (t + T)) (v (g 0)) 0 := by
      apply HasDerivAt.comp_add_const
      rw [zero_add, h₀, ← he]
      exact hf T (right_mem_Icc.mpr hT.le)
    refine hg.hasDerivWithinAt.congr_of_mem ?_ ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    intro t ht
    exact (hp t).symm.trans (hcc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd (t) (ht : t ∈ Ico 0 T) : HasDerivAt g (v (g t)) t := by
    rcases ht.1.eq_or_lt with rfl | hpos
    · have hu := hleft.union (hright 0 (left_mem_Icc.mpr hT.le))
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le] at hu
      exact hu.hasDerivAt (Icc_mem_nhds (neg_neg_of_pos hT) hT)
    · exact (hright t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds hpos ht.2)
  refine ⟨g, ?_, hp, hcc, ?_⟩
  · intro t
    let m : ℤ := toIcoDiv hT 0 t
    have hm (s : ℝ) : g (s - m • T) = g s := congrArg f (toIcoMod_sub_zsmul hT 0 s m)
    have ha := hd _ (toIcoMod_mem_Ico' hT t)
    change HasDerivAt g (v (g (t - m • T))) (t - m • T) at ha
    rw [hm] at ha
    simpa only [hm] using ha.comp_sub_const t (m • T)
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩; exact ⟨_, toIcoMod_mem_Ico' hT t, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨t, hc ht⟩

theorem PeriodicOrbit.isCompact {Γ : Set Plane} (h : PeriodicOrbit v Γ) : IsCompact Γ := by
  obtain ⟨f, hf, _, ⟨T, hT, hp⟩, rfl⟩ := h
  exact hp.compact_of_continuous hT.ne' (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt)

theorem FirstHit.mem_iff {Γ : Set Plane} (hv : LocallyLipschitz v)
    (h : FirstHit v S x y) (hΓ : PeriodicOrbit v Γ) : x ∈ Γ ↔ y ∈ Γ := by
  refine ⟨h.mem_orbit hv hΓ, ?_⟩
  obtain ⟨f, hf, _, _, rfl⟩ := hΓ
  rintro ⟨s, hs⟩
  obtain ⟨T, hT, g, h₀, h₁, hg, _⟩ := h
  have he := segment_unique_left hv hg (fun t _ => hf.shift (s-T) t)
    (by rw [h₁,show T+(s-T)=s by ring,hs])
  exact ⟨s-T, by simpa [h₀] using (he (left_mem_Icc.mpr hT.le)).symm⟩

theorem FirstHit.mono {S' : Set Plane} (h : FirstHit v S x y) (hs : S' ⊆ S) :
    FirstHit v S' x y := by
  obtain ⟨T, hT, g, h₀, h₁, hg, hs'⟩ := h
  exact ⟨T, hT, g, h₀, h₁, hg, fun t ht hmem => hs' t ht (hs hmem)⟩

end Quartic75.Dynamics
