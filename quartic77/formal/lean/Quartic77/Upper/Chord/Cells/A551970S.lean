import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A551970X

/-! # Signed bounds on the interval with left coordinate 551970/2²² -/
namespace Low77.Arc.Cell.A551970
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 551970 557842 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A551970
