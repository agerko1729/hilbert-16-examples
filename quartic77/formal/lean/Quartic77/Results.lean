import Quartic77.Moment
import Quartic77.Reference
import Quartic77.Model.Forty
import Quartic77.NearCount

namespace Quartic77.Concrete
open Quartic75.Dynamics

/-- The analytical return hypotheses are explicit in the type. -/
theorem count_of_returns (h : Count.ReturnData system) :
    (77 : ℕ∞) ≤ (hyperbolicCycles system).encard :=
  Count.seventy_seven system_lipschitz h

end Quartic77.Concrete
