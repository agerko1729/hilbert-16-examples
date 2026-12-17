import Quartic75.Exterior.PEBatch10Low0

/-! # Low integral at probe 10 -/

namespace PeakEarly.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def lowEnd : ℤ := (34606111138752179857748313234124973476385909051143694283103779852343598784692559833945358094348854862576706501084856593410702447*2^777)
def lowSum : ℤ := (5444318334000908684582315607053119696296589967176356214874187006521978256521173137132202939954422179981696470703914447*2^797)

theorem lowBound : Verify.Sum (curve .low F0 (val a0)) (val lowEnd) (val lowSum) := by
  have ht := checklow0
  have h : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S
      (38914758908009271318477400994325863857038610463549696916266886223403797701205478183595752438142459906460026519976689794582684205*2^778) lowEnd lowSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P10
