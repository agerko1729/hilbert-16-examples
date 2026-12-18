import Quartic77.Upper.Chord.Classification
import Quartic77.Upper.Chord.Count

/-! # The divided central region has at most 42 periodic orbit images -/
namespace Center77.Upper

theorem divided_count : divided.encard ≤ 42 := divided_limit count

end Center77.Upper
