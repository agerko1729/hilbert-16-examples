import Quartic75.Late.LLWallModel
import Quartic75.Center.WCPackedBase

/-! # Exact multiplication for the longer wall primitive -/
namespace DeepChord.Cert
open LateChord.Cert (WallData numer dq dk)
open MidChord.Input (m)
open MidChord.Check (qv kv sq)
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false

def resW (wd : WallData) :=
  let v := wd.sample.x
  let z := qv v
  let y := kv v
  fast (exactP (diff wd.pw)) (m*sq z*y)-numer v+
    literal wd.c*m*(dk v*sq z+m*dq v*z*y)

theorem resW_eq (wd : WallData) : wd.res = resW wd := by
  simp only [resW,fast_eq,WallData.res]
end DeepChord.Cert
