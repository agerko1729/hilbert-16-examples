import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A1769996X

/-! # Signed bounds on the interval with left coordinate 1769996/2²² -/
namespace Low77.Arc.Cell.A1769996
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 1769996 1916797 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A1769996
