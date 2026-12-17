import Quartic75.FieldSmooth
import Quartic75.Dynamics

/-! # Distinct images of the periodic trajectories in a single return band -/

namespace Cap75
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false

variable {U : Set ℝ} {P : ℝ → ℝ} {n : ℕ}

/-- The first-hit condition separates even the images of the cycles
    arising from different fixed points on the same section. -/
theorem band_traces (B : Band field U P) (q : Fin n → ℝ) (hq : Function.Injective q)
    (hf : ∀ j, q j ∈ U ∧ P (q j) = q j ∧
      ∃ d, HasStrictDerivAt P d (q j) ∧ 0 < d ∧ d ≠ 1) :
    ∃ w : Fin n → Set Plane, Function.Injective w ∧ ∀ j,
      w j ∈ hyperbolicCycles field ∧ w j = (B.segment (q j) (hf j).1).trace := by
  let w := fun j => (B.segment (q j) (hf j).1).trace
  refine ⟨w,?_,?_⟩
  · intro i j he
    apply hq
    have hm : B.line.mark (q j) ∈ w j := B.mark_mem (hf j).1 (hf j).2.1
    rw [← he] at hm
    exact B.mark_unique (hf i).1 (hf j).1 (hf i).2.1 hm
  · intro j
    obtain ⟨hx,hP,d,hd,hpos,hne⟩ := hf j
    exact ⟨B.cycle field_lipschitz hx hP hd hpos hne,rfl⟩

theorem trace_count {w : Fin n → Set Plane} (hw : Function.Injective w)
    (hm : ∀ j, w j ∈ hyperbolicCycles field) :
    (n : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  have hs : range w ⊆ hyperbolicCycles field := by rintro _ ⟨j,rfl⟩; exact hm j
  simpa using hw.encard_range.trans (encard_le_encard hs)

theorem band_count (B : Band field U P) (q : Fin n → ℝ) (hq : Function.Injective q)
    (hf : ∀ j, q j ∈ U ∧ P (q j) = q j ∧
      ∃ d, HasStrictDerivAt P d (q j) ∧ 0 < d ∧ d ≠ 1) :
    (n : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨w,hw,h⟩ := band_traces B q hq hf
  exact trace_count hw (fun j => (h j).1)

#print axioms band_traces
#print axioms band_count
end
end Cap75

