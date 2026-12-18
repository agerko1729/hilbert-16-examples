import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A2726298S
import Quartic77.Upper.Chord.Cells.A2894070S
import Quartic77.Upper.Chord.Cells.A3112174S
import Quartic77.Upper.Chord.Cells.A3355443S
import Quartic77.Upper.Chord.Cells.A3523215S
import Quartic77.Upper.Chord.Cells.A3628073S
import Quartic77.Upper.Chord.Cells.A3728736S
import Quartic77.Upper.Chord.TailCover

/-! # Joining the bounds in subdivision 9 -/
namespace Low77.Arc
noncomputable section

theorem region8 : block8 :=
  (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue Cell.A2726298.tail Cell.A2894070.whole) Cell.A3112174.whole) Cell.A3355443.whole) Cell.A3523215.whole) Cell.A3628073.whole) Cell.A3728736.whole) Low77.Last.last)

end
end Low77.Arc
