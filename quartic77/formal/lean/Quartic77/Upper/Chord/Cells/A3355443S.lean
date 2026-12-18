import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A3355443X

/-! # Signed bounds on the interval with left coordinate 3355443/2²² -/
namespace Low77.Arc.Cell.A3355443
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 3355443 3523215 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A3355443
