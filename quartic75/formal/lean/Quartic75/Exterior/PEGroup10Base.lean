import Quartic75.Exterior.PEBatch10Base0
import Quartic75.Exterior.PEBatch10Base1
import Quartic75.Exterior.PEBatch10Base2

/-! # Base integral at probe 10 -/

namespace PeakEarly.Cert.P10
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def baseEnd : ℤ := (157671807248845178360893790765473533*2^778)
def baseSum : ℤ := (115624795738485490416677920553661294275248107369242735959607908081874672979451862106235137115876111373938206707674321434523*2^795)

theorem baseBound : Verify.Sum (curve .base F0 (val a0)) (val baseEnd) (val baseSum) := by
  have ht := (join checkbase0 (join checkbase1 checkbase2))
  have h : Sum (curve .base F0 (val a0)) 9 0 Dyadic.S
      (5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465151*2^779) baseEnd baseSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P10
