import Quartic75.Full.FOPrevious
import Quartic75.Full.FOFull

/-! # Counting distinct images across the seven regions of the quartic -/
namespace Full75
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false

abbrev Index := Annular75.Index 8 1 ⊕ Fin 16

theorem index_card : Fintype.card Index = 75 := by
  simp [Index,Annular75.Index,Peak75.Index,Center75.Index,Mid75.Index]

variable {V : Center75.WindowData 11} {L : Peak75.WindowData false 8}
  {U : Peak75.WindowData true 1} {B : ∀ j, Annular75.WindowData j 3}

def AllImages (V : Center75.WindowData 11) (L : Peak75.WindowData false 8)
    (U : Peak75.WindowData true 1) (B : ∀ j, Annular75.WindowData j 3) (i : Index) (Γ : Set Plane) : Prop :=
  match i with
  | .inl k => Annular75.Image V L U B k Γ
  | .inr k => Image k Γ

theorem AllImages.cycle {i : Index} {Γ : Set Plane} (hi : AllImages V L U B i Γ) :
    Γ ∈ hyperbolicCycles field := by
  rcases i with i | i
  · exact Annular75.Image.cycle hi
  · exact (Image.mem hi).1

theorem images_of_claim
    (old : ∃ v : Annular75.Index 8 1 → Set Plane, Function.Injective v ∧ ∀ i, Annular75.Image V L U B i (v i))
    (h : Rescale.Claim) :
    ∃ v : Index → Set Plane, Function.Injective v ∧ ∀ i, AllImages V L U B i (v i) := by
  obtain ⟨v,hv,hp⟩ := old
  obtain ⟨w,hw,hq⟩ := sixteen_images_of_claim h
  have hn (i j) : v i ≠ w j := fun he =>
    Set.disjoint_left.mp separated (he ▸ image_previous (hp i)) (hq j).mem
  refine ⟨Sum.elim v w,?_,?_⟩
  · rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (hv he)
    · exact (hn i j he).elim
    · exact (hn j i he.symm).elim
    · exact congrArg Sum.inr (hw he)
  · rintro (i | i)
    · exact hp i
    · exact hq i

theorem disjoint_of_images {v : Index → Set Plane} (hv : Function.Injective v)
    (hm : ∀ i, AllImages V L U B i (v i)) :
    ∃ z : Fin 75 → Set Plane, Function.Injective z ∧ (∀ i, z i ∈ hyperbolicCycles field) ∧
      ∀ i j, i ≠ j → Disjoint (z i) (z j) := by
  let g : Fin 75 ≃ Index := (Fintype.equivFinOfCardEq index_card).symm
  have hi := hv.comp g.injective
  refine ⟨v ∘ g,hi,fun i => (hm (g i)).cycle,?_⟩
  intro i j hn
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hn (hi (PeriodicOrbit.eq_of_mem field_lipschitz
    (hm (g i)).cycle.1.1 (hm (g j)).cycle.1.1 hp hq))

theorem count_disjoint {z : Fin 75 → Set Plane} (hz : Function.Injective z)
    (hm : ∀ i, z i ∈ hyperbolicCycles field) :
    (75 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  Cap75.trace_count hz hm

theorem forget_hyperbolicity (h : (75 : ℕ∞) ≤ (hyperbolicCycles field).encard) :
    (75 : ℕ∞) ≤ (cycles field).encard :=
  h.trans (encard_le_encard (fun _ hx => hx.1))

#print axioms images_of_claim
#print axioms disjoint_of_images
end
end Full75
