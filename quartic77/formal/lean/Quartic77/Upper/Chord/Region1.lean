import Quartic77.Upper.Chord.Layout
import Quartic77.Upper.Chord.Cells.A222298S
import Quartic77.Upper.Chord.Cells.A285213S
import Quartic77.Upper.Chord.Cells.A339739S
import Quartic77.Upper.Chord.Cells.A390070S
import Quartic77.Upper.Chord.Cells.A427819S
import Quartic77.Upper.Chord.Cells.A461373S
import Quartic77.Upper.Chord.Cells.A482345S
import Quartic77.Upper.Chord.Cells.A499122S
import Quartic77.Upper.Chord.Cells.A511705S
import Quartic77.Upper.Chord.Cells.A520094S
import Quartic77.Upper.Chord.Cells.A528482S
import Quartic77.Upper.Chord.Cells.A536871S
import Quartic77.Upper.Chord.Cells.A541065S
import Quartic77.Upper.Chord.Cells.A545260S

/-! # Joining the bounds in subdivision 2 -/
namespace Low77.Arc
noncomputable section

theorem region1 : block1 :=
  ⟨by decide,by decide,grid1,
    (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue (test.glue Cell.A222298.tail Cell.A285213.whole) Cell.A339739.whole) Cell.A390070.whole) Cell.A427819.whole) Cell.A461373.whole) Cell.A482345.whole) Cell.A499122.whole) Cell.A511705.whole) Cell.A520094.whole) Cell.A528482.whole) Cell.A536871.whole) Cell.A541065.whole) Cell.A545260.head),
    Cell.A545260.reserve,Cell.A545260.body⟩

end
end Low77.Arc
