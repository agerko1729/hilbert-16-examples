import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A541065X

/-! # Signed bounds on the interval with left coordinate 541065/2²² -/
namespace Low77.Arc.Cell.A541065
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 541065 545260 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A541065
