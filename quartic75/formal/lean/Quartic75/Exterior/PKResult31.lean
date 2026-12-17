import Quartic75.Exterior.PKTotal
import Quartic75.Exterior.PKEvidence
import Quartic75.Exterior.PKNet31

/-! # Signed bound at probe 31 -/

namespace PKChord.Cert.P31
open MidChord.Poly MidChord.Poly.Model
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option Elab.async false

theorem evidence : Evidence := by
  exact checked (wd:=wd) (i:=-1) (mag:=66) probe (fun _ => wall)
    firstSum middleSum lastSum (by decide) (by norm_num) (by decide) net

end PKChord.Cert.P31
