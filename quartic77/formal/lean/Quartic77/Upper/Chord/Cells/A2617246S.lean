import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A2617246X

/-! # Signed bounds on the interval with left coordinate 2617246/2²² -/
namespace Low77.Arc.Cell.A2617246
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 2617246 2726298 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A2617246
