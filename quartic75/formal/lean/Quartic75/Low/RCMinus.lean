import Quartic75.Low.RCAssemble
import Quartic75.Low.RCGeo
import Quartic75.Low.RCFinalBox
import Quartic75.Low.RCRun06
import Quartic75.Low.RCRun07
import Quartic75.Low.RCRun08
import Quartic75.Low.RCRun09
import Quartic75.Low.RCRun10

namespace EllipseRef
open Quartic75
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem minusWithin :
    Within (uBox false) (moment 1 (rho false)) ∧
    Within (wBox false) (moment (L/A) (rho false)) ∧
    Within (endBox false) ((rho false)^(Chart.m-1:ℝ)) := by
  have u0 := Chain.begin aBox (Box.num 1) (rBox false) 0 S
  have u1 := u0.next (k:=32) Run06.computed Run06.passed
    (by decide +kernel) (by decide +kernel)
  have w0 := Chain.begin aBox cBox (rBox false) 32 Run06.st.hi
  have w1 := w0.next (k:=16) Run07.computed Run07.passed
    (by decide +kernel) (by decide +kernel)
  have w2 := w1.next (k:=8) Run08.computed Run08.passed
    (by decide +kernel) (by decide +kernel)
  have w3 := w2.next (k:=4) Run09.computed Run09.passed
    (by decide +kernel) (by decide +kernel)
  have w4 := w3.next (k:=0) Run10.computed Run10.passed
    (by decide +kernel) (by decide +kernel)
  exact assemble (q1:=uMinus) (q2:=wMinus) (q3:=endMinus) aWithin cWithin
    (rWithin false) u1 w4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms minusWithin
end EllipseRef

