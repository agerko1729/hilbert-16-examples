import Quartic75.Exterior.EPWindow
import Quartic75.Exterior.EPPhysical
import Quartic75.Center.CCNominalCount

/-! # Physical images from the two exterior peaks -/
namespace Peak75
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {m n : ℕ}

structure PeakImage (W : WindowData j n) (i : Fin n) (Γ : Set Plane) : Prop where
  cycle : Γ ∈ hyperbolicCycles field
  side : ∀ p ∈ Γ, (if j then 0 < p.2 else p.2 < 0) ∧ Chart.ellipse p < 0
  height : ∀ p ∈ Γ, Chart.energy p ∈ Ioo (-3) 0
  window : ∃ h ∈ Ioo (W.lo i) (W.hi i), (Physical.line j).mark h ∈ Γ ∧
    ∀ p ∈ Γ, |Chart.energy p - Chart.energy ((Physical.line j).mark h)| ≤ tiny

theorem PeakImage.nonempty {W : WindowData j n} {i : Fin n} {Γ : Set Plane}
    (v : PeakImage W i Γ) : Γ.Nonempty := by
  obtain ⟨h,_,hp,_⟩ := v.window
  exact ⟨_,hp⟩

theorem side_images (W : WindowData j n) (C : Scalar.Bounds j (H j)) :
    ∃ v : Fin n → Set Plane, Function.Injective v ∧ ∀ i, PeakImage W i (v i) ∧
      ∃ x, ∃ hx : Scalar.Fixed W (H j) i x,
        v i = ((Physical.band C).segment x hx.mem).trace := by
  obtain ⟨q,hq,hf⟩ := Scalar.fixed_points W C (fun _ ht => Nominal.period (Scalar.launch_subset ht))
  let B := Physical.band C
  obtain ⟨v,hv,hm⟩ := Cap75.band_traces B q hq (fun i =>
    ⟨(hf i).mem,(hf i).fixed,_,(hf i).strict,(hf i).pos,(hf i).ne⟩)
  refine ⟨v,hv,?_⟩
  intro i
  obtain ⟨hcycle,heq⟩ := hm i
  refine ⟨⟨hcycle,?_,?_,?_⟩,q i,hf i,heq⟩
  · rw [heq]
    rintro _ ⟨t,ht,rfl⟩
    exact Physical.band_side C (hf i).mem ⟨ht.1,ht.2.le⟩
  · rw [heq]
    rintro _ ⟨t,ht,rfl⟩
    exact Physical.band_height C (hf i).mem ⟨ht.1,ht.2.le⟩
  · rw [heq]
    refine ⟨q i,(hf i).window,B.mark_mem (hf i).mem (hf i).fixed,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact Physical.band_energy C (hf i).mem ⟨ht.1,ht.2.le⟩

theorem PeakImage.different {L : WindowData false m} {U : WindowData true n}
    {i : Fin m} {k : Fin n} {Γ Γ' : Set Plane}
    (hl : PeakImage L i Γ) (hu : PeakImage U k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  have h₁ : p.2 < 0 := (hl.side p hp).1
  have h₂ : 0 < p.2 := (hu.side p (he ▸ hp)).1
  exact h₁.not_gt h₂

theorem PeakImage.separated {W : WindowData j n} {i : Fin n} {k : Center75.Index 11}
    {V : Center75.WindowData 11} {Γ Γ' : Set Plane}
    (hl : PeakImage W i Γ) (hc : Center75.Image V k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  exact (hl.side p hp).2.not_gt (hc.ellipse (he ▸ hp))

abbrev Index (m n : ℕ) := Center75.Index 11 ⊕ (Fin m ⊕ Fin n)
def Image (V : Center75.WindowData 11) (L : WindowData false m) (U : WindowData true n)
    (i : Index m n) (Γ : Set Plane) : Prop :=
  match i with
  | .inl k => Center75.Image V k Γ
  | .inr (.inl k) => PeakImage L k Γ
  | .inr (.inr k) => PeakImage U k Γ

theorem Image.cycle {V : Center75.WindowData 11} {L : WindowData false m} {U : WindowData true n}
    {i : Index m n} {Γ : Set Plane} (hi : Image V L U i Γ) :
    Γ ∈ hyperbolicCycles field := by
  rcases i with k | (k | k)
  · exact Center75.Image.cycle hi
  · exact PeakImage.cycle hi
  · exact PeakImage.cycle hi

theorem images_of_bounds (V : Center75.WindowData 11) (C : ∀ j, Scalar.Bounds j (H j))
    (L : WindowData false m) (U : WindowData true n) :
    ∃ v : Index m n → Set Plane, Function.Injective v ∧ ∀ i, Image V L U i (v i) := by
  obtain ⟨s,hs,hm⟩ := Center75.images_of_windows V
  obtain ⟨l,hl,hm'⟩ := side_images L (C false)
  obtain ⟨u,hu,hm''⟩ := side_images U (C true)
  refine ⟨Sum.elim s (Sum.elim l u),?_,?_⟩
  · rintro (i | (i | i)) (j | (j | j)) he
    · exact congrArg Sum.inl (hs he)
    · exact ((hm' j).1.separated (hm i) he.symm).elim
    · exact ((hm'' j).1.separated (hm i) he.symm).elim
    · exact ((hm' i).1.separated (hm j) he).elim
    · exact congrArg (fun i => Sum.inr (Sum.inl i)) (hl he)
    · exact ((hm' i).1.different (hm'' j).1 he).elim
    · exact ((hm'' i).1.separated (hm j) he).elim
    · exact ((hm' j).1.different (hm'' i).1 he.symm).elim
    · exact congrArg (fun i => Sum.inr (Sum.inr i)) (hu he)
  · rintro (i | (i | i))
    · exact hm i
    · exact (hm' i).1
    · exact (hm'' i).1

theorem count_images {V : Center75.WindowData 11} {L : WindowData false m} {U : WindowData true n}
    {v : Index m n → Set Plane} (hv : Function.Injective v) (hm : ∀ i, Image V L U i (v i)) :
    (↑(44+m+n) : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  have hs : range v ⊆ hyperbolicCycles field := by
    rintro _ ⟨i,rfl⟩
    exact (hm i).cycle
  simpa [Index,Center75.Index,Mid75.Index,add_assoc] using hv.encard_range.trans (encard_le_encard hs)

#print axioms images_of_bounds
#print axioms count_images
end
end Peak75

