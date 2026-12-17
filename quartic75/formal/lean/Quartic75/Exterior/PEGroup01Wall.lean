import Quartic75.Exterior.PEBatch01Wall0
import Quartic75.Exterior.PEBatch01Wall1
import Quartic75.Exterior.PEBatch01Wall2
import Quartic75.Exterior.PEBatch01Wall3

/-! # Wall integral at probe 01 -/

namespace PeakEarly.Cert.P01
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def wallEnd : ℤ := Dyadic.S
def wallSum : ℤ := (-244160021970143411798924524419767591430363748175069635361269542251881687332269291031106826807918967099582045500620213752337645*2^795)

theorem wallBound : Verify.Sum (curve .wall F0 (val a0)) (val wallEnd) (val wallSum) := by
  have ht := (join (join checkwall0 checkwall1) (join checkwall2 checkwall3))
  have h : Sum (curve .wall F0 (val a0)) 13 0 Dyadic.S
      Dyadic.S wallEnd wallSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P01
