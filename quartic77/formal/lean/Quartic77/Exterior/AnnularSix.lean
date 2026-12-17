import Quartic77.Exterior.RingCert

/-! # Six hyperbolic cycles in the two exterior annuli -/

namespace Quartic77.Exterior
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false

theorem six :
    (6 : ℕ∞) ≤ {Γ ∈ hyperbolicCycles Concrete.system | ∀ p ∈ Γ, Chart.ellipse p < 0}.encard := by
  obtain ⟨s,hs,ms⟩ := Annular77.side_images (Ring77.certified false) (Annular77.bounds false)
  obtain ⟨t,ht,mt⟩ := Annular77.side_images (Ring77.certified true) (Annular77.bounds true)
  have hi : Function.Injective (Sum.elim s t) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hs h)
    · exact ((ms i).1.different (mt j).1 h).elim
    · exact ((ms j).1.different (mt i).1 h.symm).elim
    · exact congrArg Sum.inr (ht h)
  have hu : range (Sum.elim s t) ⊆
      {Γ ∈ hyperbolicCycles Concrete.system | ∀ p ∈ Γ, Chart.ellipse p < 0} := by
    rintro _ ⟨(i | i),rfl⟩
    · exact ⟨(ms i).1.cycle,fun p hp => ((ms i).1.side p hp).2⟩
    · exact ⟨(mt i).1.cycle,fun p hp => ((mt i).1.side p hp).2⟩
  simpa using hi.encard_range.trans (encard_le_encard hu)

#print axioms six

end
end Quartic77.Exterior
