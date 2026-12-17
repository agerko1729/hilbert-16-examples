import Quartic75.Exterior.PEBatch00Jump0
import Quartic75.Exterior.PEBatch00Jump1
import Quartic75.Exterior.PEBatch00Jump2

/-! # Jump integral at probe 00 -/

namespace PeakEarly.Cert.P00
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def jumpEnd : ℤ := (157671807248845178360893790765473533*2^778)
def jumpSum : ℤ := (-62408916466332432822056385116637956881638610093222529546980955264572658202926307176273503188186657496100886900845703922611*2^795)

theorem jumpBound : Verify.Sum (curve .jump F0 (val a0)) (val jumpEnd) (val jumpSum) := by
  have ht := (join checkjump0 (join checkjump1 checkjump2))
  have h : Sum (curve .jump F0 (val a0)) 9 0 Dyadic.S
      (5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465151*2^779) jumpEnd jumpSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P00
