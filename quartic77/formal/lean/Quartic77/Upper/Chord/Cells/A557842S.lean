import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A557842X

/-! # Signed bounds on the interval with left coordinate 557842/2²² -/
namespace Low77.Arc.Cell.A557842
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 557842 566231 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A557842
