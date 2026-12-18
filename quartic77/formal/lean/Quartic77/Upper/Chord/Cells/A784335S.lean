import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A784335X

/-! # Signed bounds on the interval with left coordinate 784335/2²² -/
namespace Low77.Arc.Cell.A784335
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem whole : test true (2) 784335 864027 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A784335
