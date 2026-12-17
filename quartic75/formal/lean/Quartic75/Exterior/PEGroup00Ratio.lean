import Quartic75.Exterior.PEBatch00Ratio0

/-! # Ratio integral at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def ratioEnd : ℤ := (33665365451926596287212604528894483870601680051998275749949801257826682463576268668388023850677780680283660575391692228363*2^779)
def ratioSum : ℤ := 0

theorem ratioBound : Verify.Sum (curve .ratio F0 (val a0)) (val ratioEnd) (val ratioSum) := by
  have ht := checkratio0
  have h : Sum (curve .ratio F0 (val a0)) 1 0 Dyadic.S
      (10830740992659433045228180406808920716548582325686783496759685861775864483615725089999900023844295226942934417817982702456930307*2^778) ratioEnd ratioSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P00
