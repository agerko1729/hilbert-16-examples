import Quartic75.Exterior.PEBatch01Low0

/-! # Low integral at probe 01 -/

namespace PeakEarly.Cert.P01
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def lowEnd : ℤ := (2469731183959098718270486094853606235874252297329431397457848384894082584427275267637438609752092369750948812719629056416281975*2^782)
def lowSum : ℤ := (895162307911868676424308656113922606796377705167061915458191017468678500939757689279115286815905169661177853746654200315*2^795)

theorem lowBound : Verify.Sum (curve .low F0 (val a0)) (val lowEnd) (val lowSum) := by
  have ht := checklow0
  have h : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S
      (109435106446229076343763585268261604990335128770065189151457616285940155082842631960991285505340379768329341885543538269458232607*2^778) lowEnd lowSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P01
