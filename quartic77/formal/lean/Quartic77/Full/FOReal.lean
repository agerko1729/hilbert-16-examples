import Quartic77.Full.FORealCorrect
import Quartic77.Full.FORealLam

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal

/-- The validated curves enclose the full period and its derivative in the
normalized squared height, including at both endpoints of the level band. -/
theorem Valid.correct {T : Tree} {k : Label} {w : ℝ} (h : Valid T k) (hw : w∈dom) :
    Close (1/10^350) (value T k) (fun z => period (H z)) w :=
  h.correct_of_rooted h.rooted hw

#print axioms Valid.correct
end CertReal

end
end Full77
