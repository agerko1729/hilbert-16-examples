import Quartic77.ThirtyFour
import Quartic77.Statement

/-! Express a lower bound without a convention for the maximum over all degree-four fields. -/
namespace Quartic77
open Quartic75.Dynamics Set
noncomputable section

/-- Each label identifies an isolated image of a nonconstant periodic
solution. Different labels have disjoint images. -/
def QuarticWitness (n : ℕ) : Prop :=
  ∃ p q : MvPolynomial (Fin 2) ℚ, p.totalDegree = 4 ∧ q.totalDegree = 4 ∧
    ∃ Γ : Fin n → Set Plane, Function.Injective Γ ∧
      (∀ i, Γ i ∈ hyperbolicCycles (evaluatePair p q)) ∧
      (∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))

theorem QuarticWitness.to_solutions {n : ℕ} (h : QuarticWitness n) :
    HasQuarticWithCycles n := by
  obtain ⟨p,q,hp,hq,Γ,_,hc,hd⟩ := h
  have hz (i) : ∃ z, PeriodicSolution p q z ∧ range z = Γ i := by
    obtain ⟨z,hs,hn,ht,he⟩ := (hc i).1.1
    exact ⟨z,⟨hs,hn,ht⟩,he⟩
  choose z hs he using hz
  refine ⟨p,q,hp,hq,z,hs,?_,?_⟩
  · intro i j hij
    rw [he i,he j]
    exact hd i j hij
  · intro i
    rw [he i]
    obtain ⟨U,ho,hu,hi⟩ := (hc i).1.2
    refine ⟨U,ho,hu,?_⟩
    intro u h sol
    exact hi _ ⟨u,h.1,h.2.1,h.2.2,rfl⟩ sol

namespace Concrete

theorem images_of_bound {n : ℕ} (h : (n:ℕ∞) ≤ (hyperbolicCycles system).encard) :
    ∃ Γ : Fin n → Set Plane, Function.Injective Γ ∧
      (∀ i, Γ i ∈ hyperbolicCycles system) ∧
      (∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) := by
  have he : (univ : Set (Fin n)).encard ≤ (hyperbolicCycles system).encard := by simpa using h
  obtain ⟨f,hm,hi⟩ := (Set.toFinite (univ : Set (Fin n))).exists_injOn_of_encard_le he
  have hinj : Function.Injective f := fun _ _ h => hi (mem_univ _) (mem_univ _) h
  have hp (i) : f i ∈ hyperbolicCycles system := hm (mem_univ i)
  refine ⟨f,hinj,hp,?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hij (hinj (PeriodicOrbit.eq_of_mem system_lipschitz (hp i).1.1 (hp j).1.1 hx hy))

theorem witness {n : ℕ} (h : (n:ℕ∞) ≤ (hyperbolicCycles system).encard) : QuarticWitness n :=
  ⟨polyX raw,polyZ raw,degrees.1,degrees.2,images_of_bound h⟩

theorem plain_bound {n : ℕ} (h : (n:ℕ∞) ≤ (hyperbolicCycles system).encard) :
    (n:ℕ∞) ≤ (cycles system).encard :=
  h.trans (encard_le_encard (fun _ hg => hg.1))

end Concrete
end
end Quartic77
