import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A580911X

/-! # Signed bounds on the interval with left coordinate 580911/2²² -/
namespace Low77.Arc.Cell.A580911
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 580911 595591 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A580911
