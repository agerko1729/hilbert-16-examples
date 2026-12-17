import Quartic75.Exterior.PEBatch11Low0

/-! # Low integral at probe 11 -/

namespace PeakEarly.Cert.P11
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

def lowEnd : ℤ := (34606111138752179857748313234124973476365062415394092129187282729483715685588739182429721607885408896904246669996437236677237079*2^777)
def lowSum : ℤ := (10888636668001817369164631214106239392572830488677301018447220508330629048322808079531285383573926169726510167378012153*2^796)

theorem lowBound : Verify.Sum (curve .low F0 (val a0)) (val lowEnd) (val lowSum) := by
  have ht := checklow0
  have h : Sum (curve .low F0 (val a0)) 2 0 Dyadic.S
      (77829517816018542636954801988651727714017831014661879525676038164995148096763194757358960906085217194768098908615105600423845671*2^777) lowEnd lowSum := ht.replace (by decide +kernel)
  exact h.all left (by decide) (by decide +kernel)

end PeakEarly.Cert.P11
