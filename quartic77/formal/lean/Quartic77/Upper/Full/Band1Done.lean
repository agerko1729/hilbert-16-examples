import Quartic77.Upper.Full.Band1Arc00
import Quartic77.Upper.Full.Band1Arc01
import Quartic77.Upper.Full.Band1Arc02
import Quartic77.Upper.Full.Band1Arc03
import Quartic77.Upper.Full.Band1Arc04
import Quartic77.Upper.Full.Band1Arc05
import Quartic77.Upper.Full.Band1Arc06
import Quartic77.Upper.Full.Band1Arc07
import Quartic77.Upper.Full.Band1Arc08

namespace Whole77.Broad.Band1
theorem joined : Chain s e0 e9 := by
  intro L h x a b c d
  have p1 := arc0 a b c d
  have p2 := p1.join (arc1 a b c d)
  have p3 := p2.join (arc2 a b c d)
  have p4 := p3.join (arc3 a b c d)
  have p5 := p4.join (arc4 a b c d)
  have p6 := p5.join (arc5 a b c d)
  have p7 := p6.join (arc6 a b c d)
  have p8 := p7.join (arc7 a b c d)
  exact p8.join (arc8 a b c d)
end Whole77.Broad.Band1
