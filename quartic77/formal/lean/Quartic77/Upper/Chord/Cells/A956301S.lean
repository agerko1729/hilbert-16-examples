import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A956301X

/-! # Signed bounds on the interval with left coordinate 956301/2²² -/
namespace Low77.Arc.Cell.A956301
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test true (2) 956301 994397 :=
  ready.ranges (by decide +kernel)

theorem reserve : test true (180000000000000000000000000) 994343 994373 :=
  ready.ranges (by decide +kernel)

theorem body : test true (-90000000000000000000000000) 994397 994409 :=
  ready.ranges (by decide +kernel)

theorem tail : test false (2) 994409 1031799 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A956301
