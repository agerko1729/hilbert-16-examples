import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A616563X

/-! # Signed bounds on the interval with left coordinate 616563/2²² -/
namespace Low77.Arc.Cell.A616563
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test true (2) 616563 638742 :=
  ready.ranges (by decide +kernel)

theorem reserve : test true (25000000000000000000000000) 638571 638666 :=
  ready.ranges (by decide +kernel)

theorem body : test true (-12500000000000000000000000) 638742 638780 :=
  ready.ranges (by decide +kernel)

theorem tail : test false (2) 638780 654311 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A616563
