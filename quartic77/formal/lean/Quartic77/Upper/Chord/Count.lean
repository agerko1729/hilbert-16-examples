import Quartic77.Upper.Chord.Region0
import Quartic77.Upper.Chord.Region1
import Quartic77.Upper.Chord.Region2
import Quartic77.Upper.Chord.Region3
import Quartic77.Upper.Chord.Region4
import Quartic77.Upper.Chord.Region5
import Quartic77.Upper.Chord.Region6
import Quartic77.Upper.Chord.Region7
import Quartic77.Upper.Chord.Region8

/-! # The upper bound for the two divided central return maps -/
namespace Center77.Upper
open Low77.Arc in
theorem count (j : Bool) : {h ∈ Scalar.launch | ret j h = h}.encard ≤ 21 :=
  count_from_middle j (eight j region0 region1 region2 region3 region4 region5 region6 region7 region8)

end Center77.Upper
