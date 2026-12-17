import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A738198X

/-! # Signed bounds on the interval with left coordinate 738198/2²² -/
namespace Low77.Arc.Cell.A738198
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test false (2) 738198 758256 :=
  ready.ranges (by decide +kernel)

theorem reserve : test false (190000000000000000000000000) 757788 758048 :=
  ready.ranges (by decide +kernel)

theorem body : test false (-95000000000000000000000000) 758256 758360 :=
  ready.ranges (by decide +kernel)

theorem tail : test true (2) 758360 784335 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A738198
