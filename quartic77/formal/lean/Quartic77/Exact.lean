import Quartic77.Upper.Cover
import Quartic77.Upper.Chord.Conclusion
import Quartic77.Upper.Full.Complete
import Quartic77.Upper.Detect.Conclusion

/-! # Exact count for the rational quartic with exponent 2789 -/
namespace Quartic77.Concrete
open Quartic75.Dynamics Set

private theorem covered : periodicImages ⊆
    (Center77.Upper.divided ∪ Full77.Upper.found) ∪ Upper.Exterior.regular :=
  Upper.cover Lower77.Box.Lower.checked (fun h => Whole77.High.complete h)

private theorem total_bound :
    ((Center77.Upper.divided ∪ Full77.Upper.found) ∪ Upper.Exterior.regular).encard ≤ 77 := by
  refine (encard_union_le _ _).trans ?_
  refine (add_le_add (encard_union_le _ _) Lower77.Box.Lower.regular).trans ?_
  rw [Full77.Upper.found_exact]
  have ht : Center77.Upper.divided.encard + 20 + 15 ≤ (42 : ℕ∞) + 20 + 15 :=
    add_le_add (add_le_add Center77.Upper.divided_count le_rfl) le_rfl
  exact ht.trans (by norm_num)

/-- There are no further nonconstant periodic orbit images anywhere in the plane. -/
theorem at_most_77 : periodicImages.encard ≤ 77 :=
  (encard_le_encard covered).trans total_bound

/-- All nonconstant periodic orbits are isolated and have a hyperbolic first return. -/
theorem periodic_eq_hyperbolic : periodicImages = hyperbolicCycles system :=
  exhausted_of_bound at_most_77

theorem periodic_exactly_77 : periodicImages.encard = 77 :=
  le_antisymm at_most_77 (at_least_77.trans (encard_le_encard hyperbolic_subset))

/-- The three sets of candidates exhaust the nonconstant periodic images. -/
theorem periodic_decomposition : periodicImages =
    (Center77.Upper.divided ∪ Full77.Upper.found) ∪ Upper.Exterior.regular :=
  (finite_of_encard_le_coe (k:=77) total_bound).eq_of_subset_of_encard_le' covered
    (total_bound.trans_eq periodic_exactly_77.symm)

theorem hyperbolic_exactly_77 : (hyperbolicCycles system).encard = 77 := by
  rw [← periodic_eq_hyperbolic, periodic_exactly_77]

/-- Count each limit cycle of the specified polynomial field once, by its image. -/
theorem exactly_77 : (cycles system).encard = 77 :=
  le_antisymm ((encard_le_encard cycle_subset).trans at_most_77) limit_cycles_77

/-- Exhaustion and isolation expressed in terms of the ordinary differential equation. -/
theorem exactly_77_solutions : ExactlyCycles (polyX raw) (polyZ raw) 77 :=
  solutions_of_bound at_most_77

/-- Exact sizes of the three disjoint families used for the lower bound. -/
theorem region_counts :
    clipped.encard = 42 ∧ Full77.central.encard = 20 ∧ exterior.encard = 15 := by
  have bound {a b c : ℕ∞} (ha : a ≤ clipped.encard) (hb : b ≤ exterior.encard)
      (hc : c ≤ Full77.central.encard) : a+b+c ≤ 77 :=
    (add_regions ha hb hc).trans_eq hyperbolic_exactly_77
  refine ⟨le_antisymm ?_ clipped_42,le_antisymm ?_ Full77.twenty,le_antisymm ?_ Exterior.fifteen⟩
  · by_contra! h
    have he := (ENat.add_one_le_iff (by simp : (42:ℕ∞) ≠ ⊤)).mpr h
    have hh := bound he Exterior.fifteen Full77.twenty
    norm_num at hh
  · by_contra! h
    have he := (ENat.add_one_le_iff (by simp : (20:ℕ∞) ≠ ⊤)).mpr h
    have hh := bound clipped_42 Exterior.fifteen he
    norm_num at hh
  by_contra! h
  have he := (ENat.add_one_le_iff (by simp : (15:ℕ∞) ≠ ⊤)).mpr h
  have hh := bound clipped_42 he Full77.twenty
  norm_num at hh

end Quartic77.Concrete
