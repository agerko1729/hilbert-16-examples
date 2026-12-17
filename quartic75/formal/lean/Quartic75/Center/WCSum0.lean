import Quartic75.Center.WCPanelW00
import Quartic75.Center.WCPanelW01
import Quartic75.Center.WCPanelW02
import Quartic75.Center.WCPanelW03
import Quartic75.Center.WCPanelA00
import Quartic75.Center.WCPanelA01
import Quartic75.Center.WCPanelA02
import Quartic75.Center.WCPanelA03
import Quartic75.Center.WCPanelA04
import Quartic75.Center.WCPanelA05
import Quartic75.Center.WCPanelA06
import Quartic75.Center.WCPanelA07
import Quartic75.Center.WCCollect

/-! # Panel sums at the left endpoint -/
namespace WideChord.Check
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def wallVal0 : ℤ := sumW00 + sumW01 + sumW02 + sumW03

theorem wallSum0 : WSum 4 (val a0) (val b0) (val wallVal0) := by
  have h1 := validW00.single check_sumW00
  have h2 := wplus h1 (validW01.single check_sumW01)
  have h3 := wplus h2 (validW02.single check_sumW02)
  have h4 := wplus h3 (validW03.single check_sumW03)
  exact h4

def arcVal0 : ℤ := sumA00 + sumA01 + sumA02 + sumA03 + sumA04 + sumA05 + sumA06 + sumA07

theorem arcSum0 : ASum 8 (Q (val b0)) (Q (val a0))
    (K (val b0)) (K (val a0)) (val arcVal0) := by
  have h1 := validA00.single check_sumA00
  have h2 := aplus h1 (validA01.single check_sumA01)
  have h3 := aplus h2 (validA02.single check_sumA02)
  have h4 := aplus h3 (validA03.single check_sumA03)
  have h5 := aplus h4 (validA04.single check_sumA04)
  have h6 := aplus h5 (validA05.single check_sumA05)
  have h7 := aplus h6 (validA06.single check_sumA06)
  have h8 := aplus h7 (validA07.single check_sumA07)
  exact h8

theorem net0 : 2*S < (1:ℤ)*(wallVal0+arcVal0)*10^100 := by decide +kernel
end WideChord.Check
