import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A1476395X

/-! # Signed bounds on the interval with left coordinate 1476395/2²² -/
namespace Low77.Arc.Cell.A1476395
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test false (2) 1476395 1514994 :=
  ready.ranges (by decide +kernel)

theorem reserve : test false (7100000000000000000000000000) 1514940 1514970 :=
  ready.ranges (by decide +kernel)

theorem body : test false (-3550000000000000000000000000) 1514994 1515006 :=
  ready.ranges (by decide +kernel)

theorem tail : test true (2) 1515006 1585447 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A1476395
