import Quartic75.Flow.LMSeven
import Quartic75.Flow.UMSeven

/-! # Fourteen hyperbolic cycle images of the fixed rational quartic -/

namespace Cap75
noncomputable section
open Quartic75 Dynamics Set
set_option autoImplicit false

/-- The two images lie in disjoint half-planes. -/
theorem CutImage.different {j k : Fin 7} {Γ Γ' : Set Plane}
    (hl : CutImage false j Γ) (hu : CutImage true k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp,_⟩ := hl.near
  have hneg : p.2 < 0 := (hl.side p hp).1
  have hpos : 0 < p.2 := (hu.side p (he ▸ hp)).1
  exact hneg.not_gt hpos

/-- Each index records the side of the cut and the deficit window.
    The images are pairwise distinct as sets of physical points. -/
theorem fourteen_images :
    ∃ w : Bool × Fin 7 → Set Plane, Function.Injective w ∧
      ∀ i, CutImage i.1 i.2 (w i) := by
  obtain ⟨u,hu,hl⟩ := seven_images
  obtain ⟨v,hv,hr⟩ := Upper.seven_images
  let w := fun i : Bool × Fin 7 => if i.1 then v i.2 else u i.2
  refine ⟨w,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c
    · exact congrArg (Prod.mk false) (hu he)
    · exact ((hl i).1.different (hr j).1 he).elim
    · exact ((hl j).1.different (hr i).1 he.symm).elim
    · exact congrArg (Prod.mk true) (hv he)
  · rintro ⟨b,i⟩
    cases b
    · exact (hl i).1
    · exact (hr i).1

/-- Unconditional count for the polynomial field with the exact
    rational coefficients in Quartic75.Data. -/
theorem fourteen : (14 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨w,hw,hm⟩ := fourteen_images
  have hs : range w ⊆ hyperbolicCycles field := by
    rintro _ ⟨i,rfl⟩
    exact (hm i).cycle
  simpa using hw.encard_range.trans (encard_le_encard hs)

#print axioms fourteen_images
#print axioms fourteen

end
end Cap75

