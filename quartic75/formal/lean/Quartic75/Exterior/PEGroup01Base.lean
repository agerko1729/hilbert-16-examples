import Quartic75.Exterior.PEBatch01Base0
import Quartic75.Exterior.PEBatch01Base1
import Quartic75.Exterior.PEBatch01Base2

/-! # Base integral at probe 01 -/

namespace PeakEarly.Cert.P01
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def baseEnd : ℤ := (157671807248845178360893790765473533*2^778)
def baseSum : ℤ := (35117677398001534233032953224805633010810320658048387710690798996491661697106058592942968409732837553597276189200319068995*2^796)

theorem baseBound : Verify.Sum (curve .base F0 (val a0)) (val baseEnd) (val baseSum) := by
  have ht := (join checkbase0 (join checkbase1 checkbase2))
  have h : Sum (curve .base F0 (val a0)) 9 0 Dyadic.S
      (5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465151*2^779) baseEnd baseSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P01
