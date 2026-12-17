import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A3112174X

/-! # Signed bounds on the interval with left coordinate 3112174/2²² -/
namespace Low77.Arc.Cell.A3112174
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 3112174 3355443 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A3112174
