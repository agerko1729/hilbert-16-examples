import Quartic77.Upper.Full.Band5Arc00
import Quartic77.Upper.Full.Band5Arc01
import Quartic77.Upper.Full.Band5Arc02
import Quartic77.Upper.Full.Band5Arc03
import Quartic77.Upper.Full.Band5Arc04
import Quartic77.Upper.Full.Band5Arc05
import Quartic77.Upper.Full.Band5Arc06

namespace Whole77.Broad.Band5
theorem joined : Chain s e0 e7 := by
  intro L h x a b c d
  have p1 := arc0 a b c d
  have p2 := p1.join (arc1 a b c d)
  have p3 := p2.join (arc2 a b c d)
  have p4 := p3.join (arc3 a b c d)
  have p5 := p4.join (arc4 a b c d)
  have p6 := p5.join (arc5 a b c d)
  exact p6.join (arc6 a b c d)
end Whole77.Broad.Band5
