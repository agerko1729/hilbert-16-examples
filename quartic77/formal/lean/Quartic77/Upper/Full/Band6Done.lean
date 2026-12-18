import Quartic77.Upper.Full.Band6Arc00
import Quartic77.Upper.Full.Band6Arc01
import Quartic77.Upper.Full.Band6Arc02
import Quartic77.Upper.Full.Band6Arc03
import Quartic77.Upper.Full.Band6Arc04

namespace Whole77.Broad.Band6
theorem joined : Chain s e0 e5 := by
  intro L h x a b c d
  have p1 := arc0 a b c d
  have p2 := p1.join (arc1 a b c d)
  have p3 := p2.join (arc2 a b c d)
  have p4 := p3.join (arc3 a b c d)
  exact p4.join (arc4 a b c d)
end Whole77.Broad.Band6
