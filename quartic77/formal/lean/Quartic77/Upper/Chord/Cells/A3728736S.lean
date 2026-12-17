import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A3728736X

/-! # Signed bounds on the interval with left coordinate 3728736/2²² -/
namespace Low77.Arc.Cell.A3728736
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 3728736 3791651 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A3728736
