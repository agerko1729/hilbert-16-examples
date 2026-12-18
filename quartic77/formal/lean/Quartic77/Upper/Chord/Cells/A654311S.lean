import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A654311X

/-! # Signed bounds on the interval with left coordinate 654311/2²² -/
namespace Low77.Arc.Cell.A654311
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 654311 704643 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A654311
