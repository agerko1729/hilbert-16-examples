import Quartic75.Exterior.EAWindow
import Quartic75.Exterior.EAPhysical
import Quartic75.Exterior.EACompare
import Quartic75.Exterior.EPNominalCount

/-! # Physical images from the two half-annuli -/
namespace Annular75
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {m n : ℕ}

structure AnnulusImage (W : WindowData j n) (i : Fin n) (Γ : Set Plane) : Prop where
  cycle : Γ ∈ hyperbolicCycles field
  side : ∀ p ∈ Γ, (if j then 0 < p.2 else p.2 < 0) ∧ Chart.ellipse p < 0
  height : ∀ p ∈ Γ, Chart.energy p ∈ Ioo (-53) (-5)
  window : ∃ h ∈ Ioo (W.lo i) (W.hi i), (Physical.line j).mark h ∈ Γ ∧
    ∀ p ∈ Γ, |Chart.energy p - Chart.energy ((Physical.line j).mark h)| ≤ tiny

theorem AnnulusImage.nonempty {W : WindowData j n} {i : Fin n} {Γ : Set Plane}
    (v : AnnulusImage W i Γ) : Γ.Nonempty := by
  obtain ⟨h,_,hp,_⟩ := v.window
  exact ⟨_,hp⟩

theorem side_images (W : WindowData j n) (C : Scalar.Bounds j (H j)) :
    ∃ v : Fin n → Set Plane, Function.Injective v ∧ ∀ i, AnnulusImage W i (v i) ∧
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

theorem AnnulusImage.different {L : WindowData false m} {U : WindowData true n}
    {i : Fin m} {k : Fin n} {Γ Γ' : Set Plane}
    (hl : AnnulusImage L i Γ) (hu : AnnulusImage U k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  have h₁ : p.2 < 0 := (hl.side p hp).1
  have h₂ : 0 < p.2 := (hu.side p (he ▸ hp)).1
  exact h₁.not_gt h₂

theorem AnnulusImage.separated_center {W : WindowData j n} {i : Fin n} {k : Center75.Index 11}
    {V : Center75.WindowData 11} {Γ Γ' : Set Plane}
    (hl : AnnulusImage W i Γ) (hc : Center75.Image V k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  exact (hl.side p hp).2.not_gt (hc.ellipse (he ▸ hp))

theorem AnnulusImage.separated_peak {b : Bool} {W : WindowData j n} {U : Peak75.WindowData b m}
    {i : Fin n} {k : Fin m} {Γ Γ' : Set Plane}
    (hl : AnnulusImage W i Γ) (hu : Peak75.PeakImage U k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp⟩ := hl.nonempty
  linarith only [(hl.height p hp).2,(hu.height p (he ▸ hp)).1]

abbrev Index (m n : ℕ) := Peak75.Index m n ⊕ (Fin 3 ⊕ Fin 3)

variable {V : Center75.WindowData 11} {L : Peak75.WindowData false m}
  {U : Peak75.WindowData true n} {B : ∀ j, WindowData j 3}

theorem AnnulusImage.separated {i : Fin 3} {k : Peak75.Index m n} {Γ Γ' : Set Plane}
    (hl : AnnulusImage (B j) i Γ) (hc : Peak75.Image V L U k Γ') : Γ ≠ Γ' := by
  rcases k with k | (k | k)
  · exact hl.separated_center hc
  · exact hl.separated_peak hc
  · exact hl.separated_peak hc

def Image (V : Center75.WindowData 11) (L : Peak75.WindowData false m) (U : Peak75.WindowData true n)
    (B : ∀ j, WindowData j 3) (i : Index m n) (Γ : Set Plane) : Prop :=
  match i with
  | .inl k => Peak75.Image V L U k Γ
  | .inr (.inl k) => AnnulusImage (B false) k Γ
  | .inr (.inr k) => AnnulusImage (B true) k Γ

theorem Image.cycle {i : Index m n} {Γ : Set Plane} (hi : Image V L U B i Γ) :
    Γ ∈ hyperbolicCycles field := by
  rcases i with k | (k | k)
  · exact Peak75.Image.cycle hi
  · exact AnnulusImage.cycle hi
  · exact AnnulusImage.cycle hi

theorem images_of_windows (V : Center75.WindowData 11) (L : Peak75.WindowData false m)
    (U : Peak75.WindowData true n) (B : ∀ j, WindowData j 3) :
    ∃ v : Index m n → Set Plane, Function.Injective v ∧ ∀ i, Image V L U B i (v i) := by
  obtain ⟨s,hs,hm⟩ := Peak75.images_of_windows V L U
  obtain ⟨l,hl,hm'⟩ := side_images (B false) (bounds false)
  obtain ⟨u,hu,hm''⟩ := side_images (B true) (bounds true)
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

theorem count_images {v : Index m n → Set Plane} (hv : Function.Injective v)
    (hm : ∀ i, Image V L U B i (v i)) :
    (↑(44+m+n+6) : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  have hs : range v ⊆ hyperbolicCycles field := by
    rintro _ ⟨i,rfl⟩
    exact (hm i).cycle
  simpa [Index,Peak75.Index,Center75.Index,Mid75.Index,add_assoc] using hv.encard_range.trans (encard_le_encard hs)

theorem count_of_windows (V : Center75.WindowData 11) (L : Peak75.WindowData false m)
    (U : Peak75.WindowData true n) (B : ∀ j, WindowData j 3) :
    (↑(44+m+n+6) : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨v,hv,hm⟩ := images_of_windows V L U B
  exact count_images hv hm

#print axioms images_of_windows
#print axioms count_of_windows
end
end Annular75

