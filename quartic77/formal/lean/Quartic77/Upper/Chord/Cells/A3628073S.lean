import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A3628073X

/-! # Signed bounds on the interval with left coordinate 3628073/2²² -/
namespace Low77.Arc.Cell.A3628073
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 3628073 3728736 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A3628073
