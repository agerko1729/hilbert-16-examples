import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A2139095X

/-! # Signed bounds on the interval with left coordinate 2139095/2²² -/
namespace Low77.Arc.Cell.A2139095
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 2139095 2390753 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A2139095
