import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A3523215X

/-! # Signed bounds on the interval with left coordinate 3523215/2²² -/
namespace Low77.Arc.Cell.A3523215
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 3523215 3628073 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A3523215
