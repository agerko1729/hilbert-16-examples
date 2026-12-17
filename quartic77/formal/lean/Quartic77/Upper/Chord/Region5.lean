import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A738198S
import Quartic77.Upper.Chord.Cells.A784335S
import Quartic77.Upper.Chord.Cells.A864027S
import Quartic77.Upper.Chord.Cells.A956301S

/-! # Joining the bounds in subdivision 6 -/
namespace Low77.Arc
noncomputable section

theorem region5 : block5 :=
  ⟨by decide,by decide,grid5,
    (test.glue (test.glue (test.glue Cell.A738198.tail Cell.A784335.whole) Cell.A864027.whole) Cell.A956301.head),
    Cell.A956301.reserve,Cell.A956301.body⟩

end
end Low77.Arc
