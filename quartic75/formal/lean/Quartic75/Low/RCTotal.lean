import Quartic75.Low.RCTotalBox
import Quartic75.Low.RCFinal

/-!
# A strictly negative reference value

At each cut endpoint the two quadratures and their shared power
are enclosed before we subtract the weighted endpoint expressions.
-/
namespace EllipseRef

theorem referenceWithin : Within referenceBox reference :=
  Total.differenceWithin finalWithin

theorem reference_bounds :
    -101/10^16002 < reference ∧ reference < -99/10^16002 :=
  reference_of_check referenceWithin referenceChecked

#print axioms reference_bounds

end EllipseRef
