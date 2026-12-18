import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A572522S
import Quartic77.Upper.Chord.Cells.A580911S
import Quartic77.Upper.Chord.Cells.A595591S
import Quartic77.Upper.Chord.Cells.A616563S

/-! # Joining the bounds in subdivision 4 -/
namespace Low77.Arc
noncomputable section

theorem region3 : block3 :=
  ⟨by decide,by decide,grid3,
    (test.glue (test.glue (test.glue Cell.A572522.tail Cell.A580911.whole) Cell.A595591.whole) Cell.A616563.head),
    Cell.A616563.reserve,Cell.A616563.body⟩

end
end Low77.Arc
