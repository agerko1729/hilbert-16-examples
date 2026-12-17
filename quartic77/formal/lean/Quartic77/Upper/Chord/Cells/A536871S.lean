import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A536871X

/-! # Signed bounds on the interval with left coordinate 536871/2²² -/
namespace Low77.Arc.Cell.A536871
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 536871 541065 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A536871
