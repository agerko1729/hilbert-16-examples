import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A427819X

/-! # Signed bounds on the interval with left coordinate 427819/2²² -/
namespace Low77.Arc.Cell.A427819
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 427819 461373 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A427819
