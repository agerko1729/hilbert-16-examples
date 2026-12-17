import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A339739X

/-! # Signed bounds on the interval with left coordinate 339739/2²² -/
namespace Low77.Arc.Cell.A339739
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 339739 390070 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A339739
