import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A566231X

/-! # Signed bounds on the interval with left coordinate 566231/2²² -/
namespace Low77.Arc.Cell.A566231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 566231 572522 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A566231
