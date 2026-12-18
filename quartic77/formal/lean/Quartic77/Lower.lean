import Quartic77.Macro.FirstFour

/-! A count for the specified polynomial vector field with no analytical hypotheses. -/
namespace Quartic77.Concrete
open Quartic75.Dynamics Set Fixed
noncomputable section

def clipped : Set (Set Plane) :=
  {Γ ∈ hyperbolicCycles system | ∀ p ∈ Γ, 0 < Chart.ellipse p ∧ Chart.energy p < Chart.T}

theorem clipped_lower {n : ℕ} {f : Bool × Fin n → Set Plane} (hf : Function.Injective f)
    (h : ∀ i, f i ∈ hyperbolicCycles system ∧ Center77.Region i.1 (f i)) :
    ((2*n:ℕ):ℕ∞) ≤ clipped.encard := by
  have hs : range f ⊆ clipped := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(h i).1,fun p hp => ⟨(h i).2.ellipse p hp,(h i).2.height p hp⟩⟩
  simpa using hf.encard_range.trans (encard_le_encard hs)

theorem clipped_28 : (28:ℕ∞) ≤ clipped.encard := by
  obtain ⟨f,hf,hm⟩ := Low77.twenty_eight_images
  exact clipped_lower hf hm

theorem at_least_28 : (28:ℕ∞) ≤ (hyperbolicCycles system).encard :=
  clipped_28.trans (encard_le_encard (fun _ h => h.1))

end
end Quartic77.Concrete
