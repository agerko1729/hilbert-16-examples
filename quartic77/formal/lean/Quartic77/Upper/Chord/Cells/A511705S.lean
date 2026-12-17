import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A511705X

/-! # Signed bounds on the interval with left coordinate 511705/2²² -/
namespace Low77.Arc.Cell.A511705
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 511705 520094 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A511705
