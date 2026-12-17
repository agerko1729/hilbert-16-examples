import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A2390753X

/-! # Signed bounds on the interval with left coordinate 2390753/2²² -/
namespace Low77.Arc.Cell.A2390753
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 2390753 2617246 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A2390753
