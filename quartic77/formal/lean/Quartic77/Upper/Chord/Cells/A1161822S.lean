import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A1161822X

/-! # Signed bounds on the interval with left coordinate 1161822/2²² -/
namespace Low77.Arc.Cell.A1161822
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 1161822 1333789 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A1161822
