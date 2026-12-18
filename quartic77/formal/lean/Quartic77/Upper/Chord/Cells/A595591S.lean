import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A595591X

/-! # Signed bounds on the interval with left coordinate 595591/2²² -/
namespace Low77.Arc.Cell.A595591
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 595591 616563 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A595591
