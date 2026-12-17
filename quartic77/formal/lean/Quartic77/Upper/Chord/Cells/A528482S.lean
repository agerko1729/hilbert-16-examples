import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A528482X

/-! # Signed bounds on the interval with left coordinate 528482/2²² -/
namespace Low77.Arc.Cell.A528482
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 528482 536871 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A528482
