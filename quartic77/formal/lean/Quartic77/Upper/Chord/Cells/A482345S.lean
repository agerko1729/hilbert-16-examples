import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A482345X

/-! # Signed bounds on the interval with left coordinate 482345/2²² -/
namespace Low77.Arc.Cell.A482345
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 482345 499122 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A482345
