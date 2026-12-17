import Quartic77.Upper.Chord.ArcScore
import Quartic77.Upper.Chord.Cells.A222298X

/-! # Signed bounds on the interval with left coordinate 222298/2²² -/
namespace Low77.Arc.Cell.A222298
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem head : test false (2) 222298 276444 :=
  ready.ranges (by decide +kernel)

theorem reserve : test false (3800000000000) 276390 276420 :=
  ready.ranges (by decide +kernel)

theorem body : test false (-1900000000000) 276444 276456 :=
  ready.ranges (by decide +kernel)

theorem tail : test true (2) 276456 285213 :=
  ready.ranges (by decide +kernel)

end Low77.Arc.Cell.A222298
