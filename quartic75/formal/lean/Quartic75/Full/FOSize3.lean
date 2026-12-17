import Quartic75.Full.FOSizeBox
import Quartic75.Full.FOTab3

namespace Full75.Tab3
open Level MidChord
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

private theorem ends : -128 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 128 := by decide +kernel
private theorem lam : wt L ≤ 2*S := by decide +kernel
private theorem ld : wt (dx L) ≤ 5*S := by decide +kernel
private theorem lw : 10^37*wt (dy L) ≤ S := by decide +kernel
private theorem amp : wt A ≤ 1000000*S := by decide +kernel
private theorem Ad : wt (dx A) ≤ 1000000*S := by decide +kernel
private theorem Fd : wt (dx F) ≤ 1000000*S := by decide +kernel
private theorem center : 50*Poly.wt box.radiusPoly ≤ 256^2*S := by decide +kernel

theorem sized : box.Sized := ⟨ends,lam,ld,lw,amp,Ad,Fd,center⟩
theorem ordered : box.real.Ordered := sized.ordered
theorem bound {j : ℝ} (hj : j ∈ CertReal.span) : Level.BoxBound box.real j := sized.bound hj
#print axioms sized
end Full75.Tab3

