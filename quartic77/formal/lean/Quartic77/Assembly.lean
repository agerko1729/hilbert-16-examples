import Quartic77.Lower
import Quartic77.Exterior.Count
import Quartic77.Full.FOCount

/-! Assemble three families in disjoint regions of the *same* quartic. -/
namespace Quartic77.Concrete
open Quartic75.Dynamics Set Fixed
noncomputable section

def exterior : Set (Set Plane) :=
  {Γ ∈ hyperbolicCycles system | ∀ p ∈ Γ, Chart.ellipse p < 0}

theorem clipped_disjoint_exterior : Disjoint clipped exterior := by
  apply Set.disjoint_left.mpr
  intro Γ hc he
  obtain ⟨z,_,_,_,hz⟩ := hc.1.1.1
  have hp : z 0 ∈ Γ := hz ▸ mem_range_self 0
  exact (hc.2 _ hp).1.asymm (he.2 _ hp)

theorem add_regions {l n k : ℕ∞} (hl : l ≤ clipped.encard)
    (hn : n ≤ exterior.encard) (hk : k ≤ Full77.central.encard) :
    l+n+k ≤ (hyperbolicCycles system).encard := by
  have ht : clipped ∪ exterior ⊆ Full77.previous := by
    rintro Γ (hc|he)
    · exact ⟨hc.1,fun p hp => Or.inl (hc.2 p hp).2⟩
    · exact ⟨he.1,fun p hp => Or.inr (he.2 p hp)⟩
  have h := encard_le_encard ht
  rw [encard_union_eq clipped_disjoint_exterior] at h
  exact Full77.add_counts ((add_le_add hl hn).trans h) hk

/-- The remaining input consists of scalar integral estimates. The transfer
to genuine periodic solutions and geometric separation need no hypotheses. -/
theorem seventy_seven_of_integrals (a : Center77.SignedWindows 11)
    (ha : ∀ i, 1/10000 ≤ (a.window i).left)
    (b : Exterior.Certificates) (c : Full77.Rescale.Evidence) :
    (77:ℕ∞) ≤ (hyperbolicCycles system).encard := by
  obtain ⟨f,hf,hm⟩ := Center77.extendTen a ha
  have hh : (42:ℕ∞) ≤ clipped.encard := clipped_lower hf hm
  exact add_regions hh (Exterior.count b) (Full77.twenty_of_evidence c)

end
end Quartic77.Concrete
