import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A956301S
import Quartic77.Upper.Chord.Cells.A1031799S
import Quartic77.Upper.Chord.Cells.A1161822S
import Quartic77.Upper.Chord.Cells.A1333789S
import Quartic77.Upper.Chord.Cells.A1476395S

/-! # Joining the bounds in subdivision 7 -/
namespace Low77.Arc
noncomputable section

theorem region6 : block6 :=
  ⟨by decide,by decide,grid6,
    (test.glue (test.glue (test.glue (test.glue Cell.A956301.tail Cell.A1031799.whole) Cell.A1161822.whole) Cell.A1333789.whole) Cell.A1476395.head),
    Cell.A1476395.reserve,Cell.A1476395.body⟩

end
end Low77.Arc
