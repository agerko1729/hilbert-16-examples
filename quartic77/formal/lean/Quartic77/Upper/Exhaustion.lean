import Quartic77.Conclusion
import Quartic77.ExactStatement

/-! Passing from a bound on all periodic images to exhaustion for the ODE. -/
namespace Quartic77.Concrete
open Quartic75.Dynamics Set

/-- All images of nonconstant periodic solutions of this polynomial field. -/
def periodicImages : Set (Set Plane) := {Γ | PeriodicOrbit system Γ}

theorem cycle_subset : cycles system ⊆ periodicImages := fun _ h => h.1
theorem hyperbolic_subset : hyperbolicCycles system ⊆ periodicImages := fun _ h => h.1.1

theorem exhausted_of_bound (h : periodicImages.encard ≤ 77) :
    periodicImages = hyperbolicCycles system :=
  ((finite_of_encard_le_coe (k:=77) h).eq_of_subset_of_encard_le' hyperbolic_subset
    (h.trans at_least_77)).symm

theorem solutions_of_bound (h : periodicImages.encard ≤ 77) :
    ExactlyCycles (polyX raw) (polyZ raw) 77 := by
  obtain ⟨Γ,inj,cycles,sep⟩ := disjoint_cycles_77
  have hc : (range Γ).encard = 77 := by
    rw [← image_univ, inj.encard_image, encard_univ]
    simp
  have hi : range Γ ⊆ periodicImages := by
    rintro _ ⟨i,rfl⟩
    exact (cycles i).1.1
  have all : range Γ = periodicImages :=
    (finite_of_encard_le_coe (k:=77) h).eq_of_subset_of_encard_le' hi (h.trans_eq hc.symm)
  have sol (i : Fin 77) : ∃ z,PeriodicSolution (polyX raw) (polyZ raw) z ∧ range z=Γ i := by
    obtain ⟨z,hz,hn,ht,he⟩ := (cycles i).1.1
    exact ⟨z,⟨hz,hn,ht⟩,he⟩
  choose z hs he using sol
  refine ⟨degrees.1,degrees.2,z,hs,?_,?_,?_⟩
  · intro i j hij
    rw [he i,he j]
    exact sep i j hij
  · intro i
    rw [he i]
    obtain ⟨U,ho,hu,hm⟩ := (cycles i).1.2
    exact ⟨U,ho,hu,fun u h₁ h₂ => hm _ ⟨u,h₁.1,h₁.2.1,h₁.2.2,rfl⟩ h₂⟩
  intro u hu
  have hv : range u ∈ periodicImages := ⟨u,hu.1,hu.2.1,hu.2.2,rfl⟩
  rw [← all] at hv
  obtain ⟨i,hz⟩ := hv
  refine ⟨i,hz.symm.trans (he i).symm,fun j hj => inj ?_⟩
  exact (he j).symm.trans (hj.symm.trans hz.symm)

end Quartic77.Concrete
