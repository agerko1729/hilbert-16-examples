import Quartic77.Upper.Exterior.SlopeOrder
import Quartic77.Upper.Exterior.Tables.S00
import Quartic77.Upper.Exterior.Tables.S01
import Quartic77.Upper.Exterior.Tables.S02
import Quartic77.Upper.Exterior.Tables.S03
import Quartic77.Upper.Exterior.Tables.S04
import Quartic77.Upper.Exterior.Tables.S05
import Quartic77.Upper.Exterior.Tables.S06
import Quartic77.Upper.Exterior.Tables.S07
import Quartic77.Upper.Exterior.Tables.S08
import Quartic77.Upper.Exterior.Tables.S09
import Quartic77.Upper.Exterior.Tables.S10
import Quartic77.Upper.Exterior.Tables.S11
import Quartic77.Upper.Exterior.Tables.S12
import Quartic77.Upper.Exterior.Tables.S13
import Quartic77.Upper.Exterior.Tables.S14
import Quartic77.Upper.Exterior.Tables.S15
import Quartic77.Upper.Exterior.Tables.S16
import Quartic77.Upper.Exterior.Tables.S17
import Quartic77.Upper.Exterior.Tables.S18
import Quartic77.Upper.Exterior.Tables.S19
import Quartic77.Upper.Exterior.Tables.S20
import Quartic77.Upper.Exterior.Tables.S21
import Quartic77.Upper.Exterior.Tables.S22
import Quartic77.Upper.Exterior.Tables.S23
import Quartic77.Upper.Exterior.Tables.S24
import Quartic77.Upper.Exterior.Tables.S25
import Quartic77.Upper.Exterior.Tables.S26
import Quartic77.Upper.Exterior.Tables.S27
import Quartic77.Upper.Exterior.Tables.S28
import Quartic77.Upper.Exterior.Tables.S29
import Quartic77.Upper.Exterior.Tables.S30
import Quartic77.Upper.Exterior.Tables.S31
import Quartic77.Upper.Exterior.Tables.S32
import Quartic77.Upper.Exterior.Tables.S33
import Quartic77.Upper.Exterior.Tables.S34
import Quartic77.Upper.Exterior.Tables.S35
import Quartic77.Upper.Exterior.Tables.S36

/-! # The fifteen regular exterior launch windows exhaust all their returns -/
namespace Lower77.Box.Lower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem checked : atlas.Sound where
  ok := localOK
  valid := by
    simp only [atlas,List.forall_mem_cons]
    exact ⟨Tables.S00.checked,Tables.S01.checked,Tables.S02.checked,Tables.S03.checked,Tables.S04.checked,Tables.S05.checked,Tables.S06.checked,Tables.S07.checked,Tables.S08.checked,Tables.S09.checked,Tables.S10.checked,Tables.S11.checked,Tables.S12.checked,Tables.S13.checked,Tables.S14.checked,Tables.S15.checked,Tables.S16.checked,Tables.S17.checked,Tables.S18.checked,Tables.S19.checked,Tables.S20.checked,Tables.S21.checked,Tables.S22.checked,Tables.S23.checked,Tables.S24.checked,Tables.S25.checked,Tables.S26.checked,Tables.S27.checked,Tables.S28.checked,Tables.S29.checked,Tables.S30.checked,Tables.S31.checked,Tables.S32.checked,Tables.S33.checked,Tables.S34.checked,Tables.S35.checked,Tables.S36.checked,by simp⟩

theorem exhaustive : windows.Exhaustive := layout.exhaustive checked

theorem regular : Quartic77.Upper.Exterior.regular.encard ≤ 15 :=
  Quartic77.Upper.Exterior.count_regular Quartic77.Exterior.certified exhaustive Peak77.Whole.exhaustive

#print axioms regular

end Lower77.Box.Lower
