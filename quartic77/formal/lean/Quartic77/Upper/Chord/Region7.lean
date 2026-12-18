import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A1476395S
import Quartic77.Upper.Chord.Cells.A1585447S
import Quartic77.Upper.Chord.Cells.A1769996S
import Quartic77.Upper.Chord.Cells.A1916797S
import Quartic77.Upper.Chord.Cells.A2139095S
import Quartic77.Upper.Chord.Cells.A2390753S
import Quartic77.Upper.Chord.Cells.A2617246S
import Quartic77.Upper.Chord.Cells.A2726298S

/-! # Joining the bounds in subdivision 8 -/
namespace Low77.Arc
noncomputable section

theorem region7 : block7 :=
  ⟨by decide,by decide,grid7,
    (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue Cell.A1476395.tail Cell.A1585447.whole) Cell.A1769996.whole) Cell.A1916797.whole) Cell.A2139095.whole) Cell.A2390753.whole) Cell.A2617246.whole) Cell.A2726298.head),
    Cell.A2726298.reserve,Cell.A2726298.body⟩

end
end Low77.Arc
