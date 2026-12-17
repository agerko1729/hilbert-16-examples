import Quartic77.Witness
import Quartic77.Full.FOTwenty

/-! # A lower bound for one rational planar quartic -/
namespace Quartic77
open Quartic75.Dynamics Set

namespace Concrete

/-- The three regions contribute 28, 6 and 20 pairwise distinct orbit images. -/
theorem at_least_54 : (54 : ℕ∞) ≤ (hyperbolicCycles system).encard :=
  add_regions clipped_28 Exterior.six Full77.twenty

/-- Allow all isolated nonconstant periodic orbits in the count. -/
theorem limit_cycles_54 : (54 : ℕ∞) ≤ (cycles system).encard :=
  plain_bound (n := 54) at_least_54

/-- Disjointness refers to images in the polynomial plane. -/
theorem disjoint_cycles_54 :
    ∃ Γ : Fin 54 → Set Plane, Function.Injective Γ ∧
      (∀ i, Γ i ∈ hyperbolicCycles system) ∧
      (∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) :=
  images_of_bound (n := 54) at_least_54

end Concrete

/-- See `Statement.lean` for the formulation directly in terms of the ODE. -/
theorem quartic_example_54 : HasQuarticWithCycles 54 :=
  (Concrete.witness (n := 54) Concrete.at_least_54).to_solutions

end Quartic77
