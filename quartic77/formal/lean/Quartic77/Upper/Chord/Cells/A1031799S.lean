import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A1031799X

/-! # Signed bounds on the interval with left coordinate 1031799/2²² -/
namespace Low77.Arc.Cell.A1031799
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 1031799 1161822 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A1031799
