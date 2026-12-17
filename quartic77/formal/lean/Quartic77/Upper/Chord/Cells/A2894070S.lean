import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A2894070X

/-! # Signed bounds on the interval with left coordinate 2894070/2²² -/
namespace Low77.Arc.Cell.A2894070
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 2894070 3112174 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A2894070
