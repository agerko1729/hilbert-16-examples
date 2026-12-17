import Quartic75.Exterior.PEBatch10Wall0

/-! # Wall integral at probe 10 -/

namespace PeakEarly.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def wallEnd : ℤ := Dyadic.S
def wallSum : ℤ := (-11495683561201045368571408316377970592304041553682367704142452086019227381728323026329499829138333163148601333692011685754107*2^796)

theorem wallBound : Verify.Sum (curve .wall F0 (val a0)) (val wallEnd) (val wallSum) := by
  have ht := checkwall0
  have h : Sum (curve .wall F0 (val a0)) 3 0 Dyadic.S
      Dyadic.S wallEnd wallSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P10
