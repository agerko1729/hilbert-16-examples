import Quartic75.Full.FOAnchorBase
import Quartic75.Full.FOSize3

/-! # Eighteen height samples and the initial value on the tangency ray -/
namespace Full75.Tab3
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private theorem centered : box.Centered := by decide +kernel

theorem anchors : Table.Anchors box := by
  apply Table.collect (R:=fun n => (box.anchor (n:ℤ)).check)
  all_goals decide +kernel

theorem anchor : box.real.Anchor 0 := centered.anchor sized anchors

#print axioms anchors
#print axioms anchor
end Full75.Tab3
