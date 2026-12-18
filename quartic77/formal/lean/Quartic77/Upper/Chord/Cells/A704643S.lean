import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A704643X

/-! # Signed bounds on the interval with left coordinate 704643/2²² -/
namespace Low77.Arc.Cell.A704643
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 704643 738198 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A704643
