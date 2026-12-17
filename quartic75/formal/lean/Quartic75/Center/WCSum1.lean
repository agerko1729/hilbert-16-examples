import Quartic75.Center.WCPanelW10
import Quartic75.Center.WCPanelW01
import Quartic75.Center.WCPanelW02
import Quartic75.Center.WCPanelW13
import Quartic75.Center.WCPanelA10
import Quartic75.Center.WCPanelA11
import Quartic75.Center.WCPanelA12
import Quartic75.Center.WCPanelA13
import Quartic75.Center.WCPanelA14
import Quartic75.Center.WCPanelA15
import Quartic75.Center.WCPanelA16
import Quartic75.Center.WCPanelA17
import Quartic75.Center.WCCollect

/-! # Panel sums at the right endpoint -/
namespace WideChord.Check
open MidChord.Poly MidChord.Poly.Model
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def wallVal1 : ℤ := sumW10 + sumW01 + sumW02 + sumW13

theorem wallSum1 : WSum 4 (val a1) (val b1) (val wallVal1) := by
  have h1 := validW10.single check_sumW10
  have h2 := wplus h1 (validW01.single check_sumW01)
  have h3 := wplus h2 (validW02.single check_sumW02)
  have h4 := wplus h3 (validW13.single check_sumW13)
  exact h4

def arcVal1 : ℤ := sumA10 + sumA11 + sumA12 + sumA13 + sumA14 + sumA15 + sumA16 + sumA17

theorem arcSum1 : ASum 8 (Q (val b1)) (Q (val a1))
    (K (val b1)) (K (val a1)) (val arcVal1) := by
  have h1 := validA10.single check_sumA10
  have h2 := aplus h1 (validA11.single check_sumA11)
  have h3 := aplus h2 (validA12.single check_sumA12)
  have h4 := aplus h3 (validA13.single check_sumA13)
  have h5 := aplus h4 (validA14.single check_sumA14)
  have h6 := aplus h5 (validA15.single check_sumA15)
  have h7 := aplus h6 (validA16.single check_sumA16)
  have h8 := aplus h7 (validA17.single check_sumA17)
  exact h8

theorem net1 : 2*S < (-1:ℤ)*(wallVal1+arcVal1)*10^100 := by decide +kernel
end WideChord.Check
