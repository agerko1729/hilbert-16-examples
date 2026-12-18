import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A390070X

/-! # Signed bounds on the interval with left coordinate 390070/2²² -/
namespace Low77.Arc.Cell.A390070
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 390070 427819 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A390070
