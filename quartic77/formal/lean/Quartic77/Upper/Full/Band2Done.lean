import Quartic77.Upper.Full.Band2Arc00
import Quartic77.Upper.Full.Band2Arc01
import Quartic77.Upper.Full.Band2Arc02
import Quartic77.Upper.Full.Band2Arc03
import Quartic77.Upper.Full.Band2Arc04
import Quartic77.Upper.Full.Band2Arc05
import Quartic77.Upper.Full.Band2Arc06
import Quartic77.Upper.Full.Band2Arc07
import Quartic77.Upper.Full.Band2Arc08
import Quartic77.Upper.Full.Band2Arc09
import Quartic77.Upper.Full.Band2Arc10

namespace Whole77.Broad.Band2
theorem joined : Chain s e0 e11 := by
  intro L h x a b c d
  have p1 := arc0 a b c d
  have p2 := p1.join (arc1 a b c d)
  have p3 := p2.join (arc2 a b c d)
  have p4 := p3.join (arc3 a b c d)
  have p5 := p4.join (arc4 a b c d)
  have p6 := p5.join (arc5 a b c d)
  have p7 := p6.join (arc6 a b c d)
  have p8 := p7.join (arc7 a b c d)
  have p9 := p8.join (arc8 a b c d)
  have p10 := p9.join (arc9 a b c d)
  exact p10.join (arc10 a b c d)
end Whole77.Broad.Band2
