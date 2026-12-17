import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A285213X

/-! # Signed bounds on the interval with left coordinate 285213/2²² -/
namespace Low77.Arc.Cell.A285213
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 285213 339739 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A285213
