import Quartic75.Low.RCPlus
import Quartic75.Low.RCMinus

/-! # Certified scalar enclosures for each end of the ellipse cut -/
namespace EllipseRef
open Quartic75

theorem finalWithin (i : Bool) :
    Within (uBox i) (moment 1 (rho i)) ∧
    Within (wBox i) (moment (L/A) (rho i)) ∧
    Within (endBox i) ((rho i)^(Chart.m-1:ℝ)) := by
  cases i
  · exact minusWithin
  · exact plusWithin

#print axioms finalWithin
end EllipseRef
