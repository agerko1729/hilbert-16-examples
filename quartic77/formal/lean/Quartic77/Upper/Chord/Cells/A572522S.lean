import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A572522X

/-! # Signed bounds on the interval with left coordinate 572522/2²² -/
namespace Low77.Arc.Cell.A572522
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test false (2) 572522 578496 :=
  ready.ranges (by decide +kernel)

theorem reserve : test false (6000000000000000000000000) 578442 578472 :=
  ready.ranges (by decide +kernel)

theorem body : test false (-3000000000000000000000000) 578496 578508 :=
  ready.ranges (by decide +kernel)

theorem tail : test true (2) 578508 580911 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A572522
