import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A616563S
import Quartic77.Upper.Chord.Cells.A654311S
import Quartic77.Upper.Chord.Cells.A704643S
import Quartic77.Upper.Chord.Cells.A738198S

/-! # Joining the bounds in subdivision 5 -/
namespace Low77.Arc
noncomputable section

theorem region4 : block4 :=
  ⟨by decide,by decide,grid4,
    (test.glue (test.glue (test.glue Cell.A616563.tail Cell.A654311.whole) Cell.A704643.whole) Cell.A738198.head),
    Cell.A738198.reserve,Cell.A738198.body⟩

end
end Low77.Arc
