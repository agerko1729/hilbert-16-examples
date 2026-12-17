import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A117436X

/-! # Signed bounds on the interval with left coordinate 117436/2²² -/
namespace Low77.Arc.Cell.A117436
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test false (2) 117436 167772 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A117436
