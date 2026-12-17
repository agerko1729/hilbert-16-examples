import Quartic75.Medium.UNTwentyWindows
import Quartic75.Medium.MCRelabel

/-! # The count conditional on four narrow pairs of right wall abscissas -/

namespace Mid75
open Quartic75 Dynamics

theorem twenty_two_of_brackets (b : MidChord.Brackets) :
    (22 : ℕ∞) ≤ (hyperbolicCycles field).encard :=
  twenty_two_of_windows b.toWindows

#print axioms twenty_two_of_brackets
end Mid75

