import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A117436S
import Quartic77.Upper.Chord.Cells.A167772S
import Quartic77.Upper.Chord.Cells.A222298S

/-! # Joining the bounds in subdivision 1 -/
namespace Low77.Arc
noncomputable section

theorem region0 : block0 :=
  ⟨by decide,by decide,grid0,
    (test.glue (test.glue Cell.A117436.whole Cell.A167772.whole) Cell.A222298.head),
    Cell.A222298.reserve,Cell.A222298.body⟩

end
end Low77.Arc
