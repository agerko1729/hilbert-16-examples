import Quartic77.Flow.Base
import Quartic75.DynamicsReturn

/-!
# Separation of full central ovals from the other cycles

The predicates record geometry of the entire image and make the count
independent of the numerical construction of either family.
-/

namespace Full77
open Quartic77.Fixed Quartic75.Dynamics Set
set_option autoImplicit false

def previous : Set (Set Plane) :=
  {Γ | Γ ∈ hyperbolicCycles field ∧ ∀ p ∈ Γ, Chart.energy p < Chart.T ∨ Chart.ellipse p < 0}

def central : Set (Set Plane) :=
  {Γ | Γ ∈ hyperbolicCycles field ∧ ∀ p ∈ Γ, Chart.T < Chart.energy p ∧ 0 < Chart.ellipse p}

theorem images_disjoint {Γ Γ' : Set Plane} (hp : Γ ∈ previous) (hc : Γ' ∈ central) :
    Disjoint Γ Γ' := by
  apply Set.disjoint_left.mpr
  intro p hs ht
  obtain ⟨hh,he⟩ := hc.2 p ht
  exact (hp.2 p hs).elim hh.not_gt he.not_gt

theorem separated : Disjoint previous central := by
  apply Set.disjoint_left.mpr
  intro Γ hp hc
  obtain ⟨z,_,_,_,hz⟩ := hc.1.1.1
  have h : z 0 ∈ Γ := hz ▸ mem_range_self 0
  exact Set.disjoint_left.mp (images_disjoint hp hc) h h

theorem add_counts {m n : ℕ∞} (hm : m ≤ previous.encard) (hn : n ≤ central.encard) :
    m+n ≤ (hyperbolicCycles field).encard := by
  have hs : previous ∪ central ⊆ hyperbolicCycles field :=
    union_subset (fun _ h => h.1) (fun _ h => h.1)
  have h := encard_le_encard hs
  rw [encard_union_eq separated] at h
  exact (add_le_add hm hn).trans h

#print axioms add_counts

end Full77
