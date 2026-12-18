import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A545260S
import Quartic77.Upper.Chord.Cells.A551970S
import Quartic77.Upper.Chord.Cells.A557842S
import Quartic77.Upper.Chord.Cells.A566231S
import Quartic77.Upper.Chord.Cells.A572522S

/-! # Joining the bounds in subdivision 3 -/
namespace Low77.Arc
noncomputable section

theorem region2 : block2 :=
  ⟨by decide,by decide,grid2,
    (test.glue (test.glue (test.glue (test.glue Cell.A545260.tail Cell.A551970.whole) Cell.A557842.whole) Cell.A566231.whole) Cell.A572522.head),
    Cell.A572522.reserve,Cell.A572522.body⟩

end
end Low77.Arc
