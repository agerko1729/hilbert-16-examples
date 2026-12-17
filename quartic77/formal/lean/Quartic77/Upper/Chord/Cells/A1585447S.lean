import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A1585447X

/-! # Signed bounds on the interval with left coordinate 1585447/2²² -/
namespace Low77.Arc.Cell.A1585447
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 1585447 1769996 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A1585447
