import Quartic75.Full.FOCombine
import Quartic75.Full.FOVer0
import Quartic75.Full.FOVer1
import Quartic75.Full.FOVer2
import Quartic75.Full.FOVer3
import Quartic75.Full.FOVer4
import Quartic75.Full.FOVer5

/-! # Completed arithmetic for the full central period -/
namespace Full75
set_option autoImplicit false

theorem complete : Rescale.Claim :=
  Tab.claim_of_samples Tab0.tests Tab1.tests Tab2.tests Tab3.tests Tab4.tests Tab5.tests

#print axioms complete
end Full75
