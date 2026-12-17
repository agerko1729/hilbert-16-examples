import Quartic75.Exterior.PEScoreCheck
import Quartic75.Exterior.PEScore
import Quartic75.Exterior.PEGroup00Top
import Quartic75.Exterior.PEGroup00Jump
import Quartic75.Exterior.PEGroup00Ratio
import Quartic75.Exterior.PEGroup00Wall
import Quartic75.Exterior.PEGroup00Low
import Quartic75.Exterior.PEGroup00Base
import Quartic75.Exterior.PEGroup00Patch

/-! # Signed period bound at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem turnAcc : turnOK l0 lowEnd := by decide +kernel
private theorem net : signOK false true l0 ratioEnd P00.jumpSum lowSum baseSum patchSum P00.topSum wallSum := by
  decide +kernel

theorem signed : 1/10^42 < (-1:ℝ) * test F0 := by
  have hk := score_near left net
  have hr : Verify.Ratio F0 (val ratioEnd)⁻¹ :=
    .inl ⟨hk.1,_,_,ratioBound,hk.2,rfl⟩
  have he := Verify.score_error win turn hr P00.jumpBound lowBound baseBound patchBound
    P00.topBound wallBound (check_turn left turnAcc)
  have hv := Verify.score_margin he (score_sign left net)
  change test F0 < -1/10^42 at hv
  linarith only [hv]

end PeakEarly.Cert.P00
