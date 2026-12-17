import Quartic75.Exterior.PEBatch00Low0

/-! # Low integral at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def lowEnd : ℤ := (79031397886691158984655555035315399548004853182684695798098867673896266508770341551928922053700000737936790452326426507064860143*2^777)
def lowSum : ℤ := (895162307911868676424308656113922606799971681178449614765924380589212616533536606396933687213521641482579844615305457841*2^795)

theorem lowBound : Verify.Sum (curve .low F0 (val a0)) (val lowEnd) (val lowSum) := by
  have ht := checklow0
  have h : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S
      (218870212892458152687527170536523209980768423985508108338250195608107257407511452294380685582397822402434386170813314568781653145*2^777) lowEnd lowSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P00
