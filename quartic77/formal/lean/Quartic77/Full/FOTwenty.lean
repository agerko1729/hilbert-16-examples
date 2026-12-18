import Quartic77.Full.FOComplete
import Quartic77.Full.FOObtain

namespace Full77

theorem period_checked : Rescale.Evidence := Rescale.claim_evidence complete

theorem twenty : (20 : ℕ∞) ≤ central.encard := twenty_of_evidence period_checked

end Full77
