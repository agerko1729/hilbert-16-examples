import Quartic75.Center.CCNominalFixed
import Quartic75.Medium.UNTwentyTwo

/-! # Disjointness of wide central cycles from the first twenty-two -/

namespace Center75
noncomputable section
open Quartic75 Dynamics Set
set_option autoImplicit false

variable {n : ℕ} {W : WindowData n}

theorem CutImage.different {j k : Fin n} {Γ Γ' : Set Plane}
    (hl : CutImage W false j Γ) (hu : CutImage W true k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp,_⟩ := hl.near
  have hneg : p.2 < 0 := (hl.side p hp).1
  have hpos : 0 < p.2 := (hu.side p (he ▸ hp)).1
  exact hneg.not_gt hpos

theorem CutImage.separated {j : Fin n} {k : Mid75.Index} {b : Bool} {Γ Γ' : Set Plane}
    {V : Mid75.WindowData} (hm : CutImage W b j Γ) (hs : Mid75.Image V k Γ') : Γ ≠ Γ' := by
  intro he
  obtain ⟨p,hp,_⟩ := hm.near
  exact (hm.energy hp).2.not_gt (hs.energy (he ▸ hp)).1

abbrev Index (n : ℕ) := Mid75.Index ⊕ (Bool × Fin n)

def Image (W : WindowData n) (i : Index n) (Γ : Set Plane) : Prop :=
  match i with
  | .inl j => Mid75.Image MidChord.brackets.toWindows j Γ
  | .inr j => CutImage W j.1 j.2 Γ

theorem Image.cycle {i : Index n} {Γ : Set Plane} (h : Image W i Γ) :
    Γ ∈ hyperbolicCycles field := by
  cases i with
  | inl _ => exact Mid75.Image.cycle h
  | inr _ => exact CutImage.cycle h

theorem Image.energy {i : Index n} {Γ : Set Plane} (h : Image W i Γ)
    {p : Plane} (hp : p ∈ Γ) : Chart.energy p ∈ Ioo (Chart.T-53) Chart.T := by
  cases i with
  | inl _ =>
    obtain ⟨hl,hu⟩ := Mid75.Image.energy h hp
    have ha : 40*Mid75.a^2 < 53 := by norm_num [Mid75.a]
    exact ⟨by linarith only [ha,hl],hu⟩
  | inr _ =>
    obtain ⟨hl,hu⟩ := CutImage.energy h hp
    exact ⟨hl,by linarith only [hu,sq_nonneg Mid75.a]⟩

theorem Image.near {i : Index n} {Γ : Set Plane} (h : Image W i Γ) :
    ∃ p ∈ Γ, |Chart.L p| < eps^2 := by
  cases i with
  | inl _ => exact Mid75.Image.near h
  | inr _ => exact CutImage.near h

theorem Image.ellipse {i : Index n} {Γ : Set Plane} (h : Image W i Γ)
    {p : Plane} (hp : p ∈ Γ) : 0 < Chart.ellipse p := by
  cases i with
  | inl _ => exact Mid75.Image.ellipse h hp
  | inr _ => exact (CutImage.side h p hp).2

theorem join_images {v : Bool × Fin n → Set Plane} (hv : Function.Injective v)
    (hm : ∀ i, CutImage W i.1 i.2 (v i)) :
    ∃ w : Index n → Set Plane, Function.Injective w ∧ ∀ i, Image W i (w i) := by
  obtain ⟨u,hu,hs⟩ := Mid75.twenty_two_images
  refine ⟨Sum.elim u v,?_,?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hu he)
    · exact ((hm j).separated (hs i) he.symm).elim
    · exact ((hm i).separated (hs j) he).elim
    · exact congrArg Sum.inr (hv he)
  · rintro (i|i)
    · exact hs i
    · exact hm i

theorem count_images {w : Index n → Set Plane} (hw : Function.Injective w)
    (hm : ∀ i, Image W i (w i)) :
    (↑(22+2*n) : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  have hs : range w ⊆ hyperbolicCycles field := by
    rintro _ ⟨i,rfl⟩
    exact (hm i).cycle
  simpa [Index,Mid75.Index] using hw.encard_range.trans (encard_le_encard hs)

#print axioms join_images
#print axioms count_images
end
end Center75

