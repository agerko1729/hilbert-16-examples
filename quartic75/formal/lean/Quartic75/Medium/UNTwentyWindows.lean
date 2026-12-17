import Quartic75.Medium.LNFour
import Quartic75.Medium.UNFour
import Quartic75.Medium.UNTwentyJoin

/-! # The twenty-two cycle images from four pairs of signs and slope bounds -/

namespace Mid75
noncomputable section
open Quartic75 Dynamics Set
set_option autoImplicit false

theorem eight_images (W : WindowData) :
    ∃ w : Bool × Fin 4 → Set Plane, Function.Injective w ∧
      ∀ i, CutImage W i.1 i.2 (w i) := by
  obtain ⟨u,hu,hl⟩ := four_images W
  obtain ⟨v,hv,hr⟩ := Upper.four_images W
  let w := fun i : Bool × Fin 4 => if i.1 then v i.2 else u i.2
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

theorem images_of_windows (W : WindowData) :
    ∃ w : Index → Set Plane, Function.Injective w ∧ ∀ i, Image W i (w i) := by
  obtain ⟨w,hw,hm⟩ := eight_images W
  exact join_images hw hm

theorem twenty_two_of_windows (W : WindowData) : (22 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨w,hw,hm⟩ := images_of_windows W
  exact count_images hw hm

#print axioms twenty_two_of_windows
end
end Mid75

