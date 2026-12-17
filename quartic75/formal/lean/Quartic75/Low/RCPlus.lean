import Quartic75.Low.RCAssemble
import Quartic75.Low.RCGeo
import Quartic75.Low.RCFinalBox
import Quartic75.Low.RCRun00
import Quartic75.Low.RCRun01
import Quartic75.Low.RCRun02
import Quartic75.Low.RCRun03
import Quartic75.Low.RCRun04
import Quartic75.Low.RCRun05

namespace EllipseRef
open Quartic75
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem plusWithin :
    Within (uBox true) (moment 1 (rho true)) ∧
    Within (wBox true) (moment (L/A) (rho true)) ∧
    Within (endBox true) ((rho true)^(Chart.m-1:ℝ)) := by
  have u0 := Chain.begin aBox (Box.num 1) (rBox true) 0 S
  have u1 := u0.next (k:=16) Run00.computed Run00.passed
    (by decide +kernel) (by decide +kernel)
  have u2 := u1.next (k:=26) Run01.computed Run01.passed
    (by decide +kernel) (by decide +kernel)
  have u3 := u2.next (k:=30) Run02.computed Run02.passed
    (by decide +kernel) (by decide +kernel)
  have u4 := u3.next (k:=32) Run03.computed Run03.passed
    (by decide +kernel) (by decide +kernel)
  have w0 := Chain.begin aBox cBox (rBox true) 32 Run03.st.hi
  have w1 := w0.next (k:=13) Run04.computed Run04.passed
    (by decide +kernel) (by decide +kernel)
  have w2 := w1.next (k:=0) Run05.computed Run05.passed
    (by decide +kernel) (by decide +kernel)
  exact assemble (q1:=uPlus) (q2:=wPlus) (q3:=endPlus) aWithin cWithin
    (rWithin true) u4 w2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms plusWithin
end EllipseRef

