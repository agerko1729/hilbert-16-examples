import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A1916797X

/-! # Signed bounds on the interval with left coordinate 1916797/2²² -/
namespace Low77.Arc.Cell.A1916797
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 1916797 2139095 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A1916797
