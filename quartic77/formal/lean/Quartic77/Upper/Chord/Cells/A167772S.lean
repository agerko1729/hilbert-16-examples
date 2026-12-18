import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A167772X

/-! # Signed bounds on the interval with left coordinate 167772/2²² -/
namespace Low77.Arc.Cell.A167772
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 167772 222298 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A167772
