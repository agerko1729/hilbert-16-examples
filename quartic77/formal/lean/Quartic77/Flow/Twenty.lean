import Quartic77.Flow.Central
import Quartic77.Model.SignedTen

/-! # Twenty distinct hyperbolic cycles of the concrete quartic at the tangency -/

namespace Center77
open Quartic75.Dynamics
noncomputable section

theorem twenty_images :
    ∃ f : Bool × Fin 10 → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Region i.1 (f i) := by
  obtain ⟨s, _⟩ := Quartic77.Chord.signedTen
  exact clipped_images s

theorem twenty : 20 ≤ (hyperbolicCycles Quartic77.Concrete.system).encard := by
  obtain ⟨s, _⟩ := Quartic77.Chord.signedTen
  exact clipped_count s

/-- Append any number of larger deficit brackets to the ten at the tangency. -/
theorem extendTen {n : ℕ} (a : SignedWindows n)
    (ha : ∀ i, 1/10000 ≤ (a.window i).left) :
    ∃ f : Bool × Fin (10+n) → Set Plane, Function.Injective f ∧
      ∀ i, f i ∈ hyperbolicCycles Quartic77.Concrete.system ∧ Region i.1 (f i) := by
  obtain ⟨s, hs⟩ := Quartic77.Chord.signedTen
  exact clipped_images (s.join a (s.apart a hs ha))

end
end Center77
