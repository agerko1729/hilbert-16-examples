import Quartic75.Full.FORegion
import Quartic75.Exterior.EAImages

/-! # The earlier windows lie outside the full central region -/
namespace Full75
open Quartic75 Dynamics Set
set_option autoImplicit false
variable {m n : ℕ} {V : Center75.WindowData 11}
  {L : Peak75.WindowData false m} {U : Peak75.WindowData true n}
  {B : ∀ j, Annular75.WindowData j 3}

theorem image_previous {i : Annular75.Index m n} {Γ : Set Plane}
    (hi : Annular75.Image V L U B i Γ) : Γ ∈ previous := by
  refine ⟨hi.cycle,?_⟩
  intro p hp
  rcases i with (i | (i | i)) | (i | i)
  · exact Or.inl (Center75.Image.energy hi hp).2
  · exact Or.inr (Peak75.PeakImage.side hi p hp).2
  · exact Or.inr (Peak75.PeakImage.side hi p hp).2
  · exact Or.inr (Annular75.AnnulusImage.side hi p hp).2
  · exact Or.inr (Annular75.AnnulusImage.side hi p hp).2

theorem previous_of_images {v : Annular75.Index m n → Set Plane}
    (hv : Function.Injective v) (hm : ∀ i, Annular75.Image V L U B i (v i)) :
    (↑(44+m+n+6) : ℕ∞) ≤ previous.encard := by
  have hs : range v ⊆ previous := by
    rintro _ ⟨i,rfl⟩
    exact image_previous (hm i)
  simpa [Annular75.Index,Peak75.Index,Center75.Index,Mid75.Index,add_assoc] using
    hv.encard_range.trans (encard_le_encard hs)

theorem previous_of_windows (V : Center75.WindowData 11) (L : Peak75.WindowData false m)
    (U : Peak75.WindowData true n) (B : ∀ j, Annular75.WindowData j 3) :
    (↑(44+m+n+6) : ℕ∞) ≤ previous.encard := by
  obtain ⟨_,hi,hm⟩ := Annular75.images_of_windows V L U B
  exact previous_of_images hi hm

#print axioms previous_of_windows
end Full75
