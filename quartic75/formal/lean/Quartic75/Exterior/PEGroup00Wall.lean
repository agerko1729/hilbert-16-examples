import Quartic75.Exterior.PEBatch00Wall0
import Quartic75.Exterior.PEBatch00Wall1
import Quartic75.Exterior.PEBatch00Wall2
import Quartic75.Exterior.PEBatch00Wall3

/-! # Wall integral at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def wallEnd : ℤ := Dyadic.S
def wallSum : ℤ := (-244160021970143411798924524419767591431111853838848466594577388989621086070247464809675789933513063894762284489681514012766507*2^795)

theorem wallBound : Verify.Sum (curve .wall F0 (val a0)) (val wallEnd) (val wallSum) := by
  have ht := (join (join checkwall0 checkwall1) (join checkwall2 checkwall3))
  have h : Sum (curve .wall F0 (val a0)) 13 0 Dyadic.S
      Dyadic.S wallEnd wallSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P00
