import Quartic75.Full.FOJoins
import Quartic75.Full.FOAnchor
import Quartic75.Full.FOSampleValid
import Quartic75.Full.FOSizeLabel
import Quartic75.Full.FOSize0
import Quartic75.Full.FOSize1
import Quartic75.Full.FOSize2
import Quartic75.Full.FOSize4
import Quartic75.Full.FOSize5

/-! # The six finite checklists suffice for the full central certificate -/
namespace Full75.Tab
set_option autoImplicit false

theorem claim_of_samples (s0 : Table.Samples Tab0.box label) (s1 : Table.Samples Tab1.box label)
    (s2 : Table.Samples Tab2.box label) (s3 : Table.Samples Tab3.box label)
    (s4 : Table.Samples Tab4.box label) (s5 : Table.Samples Tab5.box label) : Rescale.Claim :=
  claim valid (s0.valid Tab0.sized bound) (s1.valid Tab1.sized bound)
    (s2.valid Tab2.sized bound) (s3.valid Tab3.sized bound)
    (s4.valid Tab4.sized bound) (s5.valid Tab5.sized bound) Tab3.anchor

#print axioms claim_of_samples
end Full75.Tab
