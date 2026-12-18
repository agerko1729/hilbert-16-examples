import Quartic77.Witness
import Quartic77.Macro.FortyTwo
import Quartic77.Full.FOTwenty
import Quartic77.Exterior.Fifteen

/-! # A lower bound for one rational planar quartic -/
namespace Quartic77
open Quartic75.Dynamics Set

namespace Concrete

/-- The three regions contribute 42, 15 and 20 pairwise distinct orbit images. -/
theorem at_least_77 : (77 : ℕ∞) ≤ (hyperbolicCycles system).encard :=
  add_regions clipped_42 Exterior.fifteen Full77.twenty

/-- Allow all isolated nonconstant periodic orbits in the count. -/
theorem limit_cycles_77 : (77 : ℕ∞) ≤ (cycles system).encard :=
  plain_bound (n := 77) at_least_77

/-- Disjointness refers to images in the polynomial plane. -/
theorem disjoint_cycles_77 :
    ∃ Γ : Fin 77 → Set Plane, Function.Injective Γ ∧
      (∀ i, Γ i ∈ hyperbolicCycles system) ∧
      (∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) :=
  images_of_bound (n := 77) at_least_77

end Concrete

/-- See `Statement.lean` for the formulation directly in terms of the ODE. -/
theorem quartic_example_77 : HasQuarticWithCycles 77 :=
  (Concrete.witness (n := 77) Concrete.at_least_77).to_solutions

end Quartic77
