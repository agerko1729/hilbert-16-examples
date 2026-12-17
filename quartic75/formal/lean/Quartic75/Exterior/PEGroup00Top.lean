import Quartic75.Exterior.PEBatch00Top0

/-! # Top integral at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def topEnd : ℤ := Dyadic.S
def topSum : ℤ := (1348760250587654886646893092039392153066269521813308737544912329034161657638452118932075344739511596768347812480625*2^797)

theorem topBound : Verify.Sum (curve .top F0 (val a0)) (val topEnd) (val topSum) := by
  have ht := checktop0
  have h : Sum (curve .top F0 (val a0)) 1 0 Dyadic.S
      Dyadic.S topEnd topSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P00
