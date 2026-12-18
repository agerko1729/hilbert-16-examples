import Quartic77.Full.FOCombine
import Quartic77.Full.FOVer0
import Quartic77.Full.FOVer1
import Quartic77.Full.FOVer2
import Quartic77.Full.FOVer3
import Quartic77.Full.FOVer4
import Quartic77.Full.FOVer5

/-! # Completed arithmetic for the full central period -/
namespace Full77
set_option autoImplicit false

theorem complete : Rescale.Claim :=
  Tab.claim_of_samples Tab0.tests Tab1.tests Tab2.tests Tab3.tests Tab4.tests Tab5.tests

#print axioms complete
end Full77
