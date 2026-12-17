import Quartic75.Medium.LNFourBase
import Quartic75.Flow.UMFourteen

/-! # Combining two scales without duplicating any physical image -/

namespace Mid75
noncomputable section
open Quartic75 Dynamics Set
set_option autoImplicit false

variable {W : WindowData}

theorem CutImage.different {j k : Fin 4} {Γ Γ' : Set Plane}
    (hl : CutImage W false j Γ) (hu : CutImage W true k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp,_⟩ := hl.near
  have hneg : p.2 < 0 := (hl.side p hp).1
  have hpos : 0 < p.2 := (hu.side p (he ▸ hp)).1
  exact hneg.not_gt hpos

theorem CutImage.separated {j : Fin 4} {k : Fin 7} {b c : Bool} {Γ Γ' : Set Plane}
    (hm : CutImage W b j Γ) (hs : Cap75.CutImage c k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp,_⟩ := hm.near
  exact (hm.energy hp).2.not_gt (hs.energy (he ▸ hp)).1

/-- The side and deficit window are retained for each of the two scales. -/
abbrev Index := (Bool × Fin 7) ⊕ (Bool × Fin 4)

def Image (W : WindowData) (i : Index) (Γ : Set Plane) : Prop :=
  match i with
  | .inl j => Cap75.CutImage j.1 j.2 Γ
  | .inr j => CutImage W j.1 j.2 Γ

theorem Image.cycle {i : Index} {Γ : Set Plane} (h : Image W i Γ) :
    Γ ∈ hyperbolicCycles field := by
  cases i with
  | inl _ => exact Cap75.CutImage.cycle h
  | inr _ => exact CutImage.cycle h

/-- A common energy range for both scales, below the tangency. -/
theorem Image.energy {i : Index} {Γ : Set Plane} (h : Image W i Γ)
    {p : Plane} (hp : p ∈ Γ) : Chart.energy p ∈ Ioo (Chart.T-40*a^2) Chart.T := by
  cases i with
  | inl j =>
    obtain ⟨hl,hu⟩ := Cap75.CutImage.energy h hp
    have ha : Cap75.a ≤ a := Cap75.a_bounds.2.le.trans (by norm_num [a])
    have hq := pow_le_pow_left₀ Cap75.a_pos.le ha 2
    exact ⟨by linarith only [hq,hl],hu⟩
  | inr j =>
    obtain ⟨hl,hu⟩ := CutImage.energy h hp
    exact ⟨hl,by linarith only [hu,sq_nonneg Cap75.a]⟩

theorem Image.near {i : Index} {Γ : Set Plane} (h : Image W i Γ) :
    ∃ p ∈ Γ, |Chart.L p| < eps^2 := by
  cases i with
  | inl _ => exact Cap75.CutImage.near h
  | inr _ => exact CutImage.near h

theorem Image.ellipse {i : Index} {Γ : Set Plane} (h : Image W i Γ)
    {p : Plane} (hp : p ∈ Γ) : 0 < Chart.ellipse p := by
  cases i with
  | inl _ => exact (Cap75.CutImage.side h p hp).2
  | inr _ => exact (CutImage.side h p hp).2

/-- The old and new images are separated by the level T-40*a_*². -/
theorem join_images {v : Bool × Fin 4 → Set Plane} (hv : Function.Injective v)
    (hm : ∀ i, CutImage W i.1 i.2 (v i)) :
    ∃ w : Index → Set Plane, Function.Injective w ∧ ∀ i, Image W i (w i) := by
  obtain ⟨u,hu,hs⟩ := Cap75.fourteen_images
  refine ⟨Sum.elim u v,?_,?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hu he)
    · exact ((hm j).separated (hs i) he.symm).elim
    · exact ((hm i).separated (hs j) he).elim
    · exact congrArg Sum.inr (hv he)
  · rintro (i|i)
    · exact hs i
    · exact hm i

theorem count_images {w : Index → Set Plane} (hw : Function.Injective w)
    (hm : ∀ i, Image W i (w i)) : (22 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  have hs : range w ⊆ hyperbolicCycles field := by
    rintro _ ⟨i,rfl⟩
    exact (hm i).cycle
  simpa [Index] using hw.encard_range.trans (encard_le_encard hs)

#print axioms join_images
#print axioms count_images
end
end Mid75

