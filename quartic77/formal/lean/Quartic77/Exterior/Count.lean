import Quartic77.Exterior.AnnularWindow

/-! # Combining the two peaks with the two parts of the exterior annulus -/

namespace Quartic77.Exterior
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false

abbrev Index := (Fin 8 ⊕ Fin 1) ⊕ (Fin 3 ⊕ Fin 3)

/-- The certificates for the two peak periods and the two annular periods. -/
structure Certificates where
  lower : Peak77.WindowData false 8
  upper : Peak77.WindowData true 1
  annulus : ∀ j, Annular77.WindowData j 3

variable (C : Certificates)

def Image (i : Index) (Γ : Set Plane) : Prop :=
  match i with
  | .inl (.inl k) => Peak77.PeakImage C.lower k Γ
  | .inl (.inr k) => Peak77.PeakImage C.upper k Γ
  | .inr (.inl k) => Annular77.AnnulusImage (C.annulus false) k Γ
  | .inr (.inr k) => Annular77.AnnulusImage (C.annulus true) k Γ

theorem Image.cycle {i : Index} {Γ : Set Plane} (h : Image C i Γ) :
    Γ ∈ hyperbolicCycles Concrete.system := by
  rcases i with (k | k) | (k | k)
  · exact Peak77.PeakImage.cycle h
  · exact Peak77.PeakImage.cycle h
  · exact Annular77.AnnulusImage.cycle h
  · exact Annular77.AnnulusImage.cycle h

theorem Image.exterior {i : Index} {Γ : Set Plane} (h : Image C i Γ) :
    Γ.Nonempty ∧ ∀ p ∈ Γ, Chart.ellipse p < 0 := by
  rcases i with (k | k) | (k | k)
  · exact ⟨Peak77.PeakImage.nonempty h, fun p hp => (Peak77.PeakImage.side h p hp).2⟩
  · exact ⟨Peak77.PeakImage.nonempty h, fun p hp => (Peak77.PeakImage.side h p hp).2⟩
  · exact ⟨Annular77.AnnulusImage.nonempty h, fun p hp => (Annular77.AnnulusImage.side h p hp).2⟩
  · exact ⟨Annular77.AnnulusImage.nonempty h, fun p hp => (Annular77.AnnulusImage.side h p hp).2⟩

private theorem join {α β γ : Type*} {v : α → γ} {w : β → γ}
    (hv : Function.Injective v) (hw : Function.Injective w)
    (hd : ∀ i j, v i ≠ w j) : Function.Injective (Sum.elim v w) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hv h)
  · exact (hd _ _ h).elim
  · exact (hd _ _ h.symm).elim
  · exact congrArg Sum.inr (hw h)

theorem images : ∃ v : Index → Set Plane, Function.Injective v ∧ ∀ i, Image C i (v i) := by
  obtain ⟨l,hl,ml⟩ := Peak77.side_images C.lower (Peak77.bounds false)
  obtain ⟨u,hu,mu⟩ := Peak77.side_images C.upper (Peak77.bounds true)
  obtain ⟨s,hs,ms⟩ := Annular77.side_images (C.annulus false) (Annular77.bounds false)
  obtain ⟨t,ht,mt⟩ := Annular77.side_images (C.annulus true) (Annular77.bounds true)
  refine ⟨Sum.elim (Sum.elim l u) (Sum.elim s t),?_,?_⟩
  · refine join (join hl hu (fun i j => (ml i).1.different (mu j).1))
      (join hs ht (fun i j => (ms i).1.different (mt j).1)) ?_
    rintro (i | i) (j | j)
    · exact ((ms j).1.separated_peak (ml i).1).symm
    · exact ((mt j).1.separated_peak (ml i).1).symm
    · exact ((ms j).1.separated_peak (mu i).1).symm
    · exact ((mt j).1.separated_peak (mu i).1).symm
  · rintro ((i | i) | (i | i))
    · exact (ml i).1
    · exact (mu i).1
    · exact (ms i).1
    · exact (mt i).1

theorem count (C : Certificates) :
    (15 : ℕ∞) ≤ {Γ ∈ hyperbolicCycles Concrete.system | ∀ p ∈ Γ, Chart.ellipse p < 0}.encard := by
  obtain ⟨v,hv,hm⟩ := images C
  have hs : range v ⊆ {Γ ∈ hyperbolicCycles Concrete.system | ∀ p ∈ Γ, Chart.ellipse p < 0} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Image.cycle C (hm i),(Image.exterior C (hm i)).2⟩
  simpa [Index] using hv.encard_range.trans (encard_le_encard hs)

end
end Quartic77.Exterior
