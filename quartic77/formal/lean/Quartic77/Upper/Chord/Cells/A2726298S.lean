import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A2726298X

/-! # Signed bounds on the interval with left coordinate 2726298/2²² -/
namespace Low77.Arc.Cell.A2726298
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test true (2) 2726298 2805381 :=
  ready.ranges (by decide +kernel)

theorem reserve : test true (7700000000000000000000000000000) 2805327 2805357 :=
  ready.ranges (by decide +kernel)

theorem body : test true (-3850000000000000000000000000000) 2805381 2805393 :=
  ready.ranges (by decide +kernel)

theorem tail : test false (2) 2805393 2894070 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A2726298
