import Quartic75.Exterior.PEBatch11Wall0

/-! # Wall integral at probe 11 -/

namespace PeakEarly.Cert.P11
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def wallEnd : ℤ := Dyadic.S
def wallSum : ℤ := (-11495683561201045368571408316377970592292321207463608374939922342398992199889970198973578591724604974651398900924013894625273*2^796)

theorem wallBound : Verify.Sum (curve .wall F0 (val a0)) (val wallEnd) (val wallSum) := by
  have ht := checkwall0
  have h : Sum (curve .wall F0 (val a0)) 3 0 Dyadic.S
      Dyadic.S wallEnd wallSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P11
