import Quartic75.Full.FOJoinBase
import Quartic75.Full.FOTabLabel
import Quartic75.Full.FOEnd0
import Quartic75.Full.FOEnd1
import Quartic75.Full.FOEnd2
import Quartic75.Full.FOEnd3
import Quartic75.Full.FOEnd4
import Quartic75.Full.FOEnd5

/-! # Numeric join, closure, and moment checks for the six panels -/
namespace Full75.Tab
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem oddOK : Ends.Small (MidChord.Poly.plus Tab0.ends.am Tab5.ends.ap) := by decide +kernel

theorem moments : Ends.total Tab0.ends Tab1.ends Tab2.ends Tab3.ends Tab4.ends Tab5.ends =
    Rescale.pCoeffs := by decide +kernel

theorem oddCoeffs : Level.atT label.V 0 = Rescale.vCoeffs := by decide +kernel

noncomputable section
def tree := Ends.panels Tab0.box Tab1.box Tab2.box Tab3.box Tab4.box Tab5.box

theorem join0 : CertReal.Join Tab0.box.real Tab1.box.real :=
  Tab0.checked.join Tab1.checked rfl (by decide +kernel)

theorem join1 : CertReal.Join Tab1.box.real Tab2.box.real :=
  Tab1.checked.join Tab2.checked rfl (by decide +kernel)

theorem join2 : CertReal.Join Tab2.box.real Tab3.box.real :=
  Tab2.checked.join Tab3.checked rfl (by decide +kernel)

theorem join3 : CertReal.Join Tab3.box.real Tab4.box.real :=
  Tab3.checked.join Tab4.checked rfl (by decide +kernel)

theorem join4 : CertReal.Join Tab4.box.real Tab5.box.real :=
  Tab4.checked.join Tab5.checked rfl (by decide +kernel)

theorem score (w : ℝ) : tree.score w = Ends.eval Rescale.pCoeffs w := by
  rw [tree,Ends.score_six Tab0.checked Tab1.checked Tab2.checked Tab3.checked Tab4.checked Tab5.checked,
    moments]

variable (hk : label.real.Valid)
  (h0 : Tab0.box.real.Valid label.real) (h1 : Tab1.box.real.Valid label.real)
  (h2 : Tab2.box.real.Valid label.real) (h3 : Tab3.box.real.Valid label.real)
  (h4 : Tab4.box.real.Valid label.real) (h5 : Tab5.box.real.Valid label.real)
  (hA : Tab3.box.real.Anchor 0)
include hk h0 h1 h2 h3 h4 h5 hA

theorem tree_valid : CertReal.Valid tree label.real :=
  Ends.valid_six hk h0 h1 h2 h3 h4 h5 hA rfl rfl join0 join1 join2 join3 join4 (Tab0.checked.closure Tab5.checked oddOK)

theorem claim : Rescale.Claim :=
  Ends.claim (tree_valid hk h0 h1 h2 h3 h4 h5 hA) score oddCoeffs

#print axioms claim
end
end Full75.Tab
