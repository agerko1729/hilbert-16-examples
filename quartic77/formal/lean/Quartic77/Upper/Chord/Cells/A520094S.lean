import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A520094X

/-! # Signed bounds on the interval with left coordinate 520094/2²² -/
namespace Low77.Arc.Cell.A520094
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 520094 528482 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A520094
