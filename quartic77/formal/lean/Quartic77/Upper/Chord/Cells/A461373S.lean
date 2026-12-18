import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A461373X

/-! # Signed bounds on the interval with left coordinate 461373/2²² -/
namespace Low77.Arc.Cell.A461373
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 461373 482345 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A461373
