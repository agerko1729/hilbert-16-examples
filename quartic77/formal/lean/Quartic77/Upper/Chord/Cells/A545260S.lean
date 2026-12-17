import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A545260X

/-! # Signed bounds on the interval with left coordinate 545260/2²² -/
namespace Low77.Arc.Cell.A545260
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test true (2) 545260 549299 :=
  ready.ranges (by decide +kernel)

theorem reserve : test true (2200000000000000000000000) 549245 549275 :=
  ready.ranges (by decide +kernel)

theorem body : test true (-1100000000000000000000000) 549299 549311 :=
  ready.ranges (by decide +kernel)

theorem tail : test false (2) 549311 551970 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A545260
