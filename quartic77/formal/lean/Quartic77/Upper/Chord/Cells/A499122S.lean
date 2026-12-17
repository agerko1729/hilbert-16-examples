import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A499122X

/-! # Signed bounds on the interval with left coordinate 499122/2²² -/
namespace Low77.Arc.Cell.A499122
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 499122 511705 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A499122
