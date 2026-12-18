import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A864027X

/-! # Signed bounds on the interval with left coordinate 864027/2²² -/
namespace Low77.Arc.Cell.A864027
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 864027 956301 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A864027
