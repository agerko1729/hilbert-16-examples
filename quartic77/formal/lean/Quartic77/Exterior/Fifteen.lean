import Quartic77.Exterior.Count
import Quartic77.Exterior.RingCert
import Quartic77.Exterior.PKPairs
import Quartic77.Early.Window

/-!
# The fifteen exterior cycles

Here "exterior" means that the equation of the inner ellipse, in physical
coordinates, is negative. A cycle is the image of a periodic trajectory.
Counting images avoids counting different initial points of one orbit.

* `Ring77.certified` gives three annular windows on each side of the cut.
  `RingScale` separates the small reference term and the two contributions
  from the inner and outer arcs. `RingCert` bounds the signs and slopes.
* `Peak77.early` treats three heights on the larger divided peak contour.
* `PK77.lower` and `PK77.upper` treat five further divided contours and
  one whole oval. Each PKRow module checks a dyadic polynomial approximation
  of a period integral at one height. `PKTotal` bounds the integral error
  from integer residuals, and `PKLabel` uses curvature and the secant
  between adjacent probes to bound the slope throughout the interval.

The windows test the limiting periods. The comparison results in
`PeakScalar` and `AnnularScalar` control the value and derivative of
the displacement for the specified field. `PeakWindow`, `AnnularWindow`
and `Count` turn their fixed points into distinct hyperbolic orbit images.
-/

namespace Peak77.WindowData
noncomputable section
set_option autoImplicit false

def append {b : Bool} {m n : ℕ} (U : WindowData b m) (V : WindowData b n)
    (h : ∀ i j, U.hi i < V.lo j) : WindowData b (m+n) where
  lo := Fin.append U.lo V.lo
  hi := Fin.append U.hi V.hi
  sign := Fin.append U.sign V.sign
  abs_sign := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.abs_sign i
    | right i => simpa only [Fin.append_right] using V.abs_sign i
  windows := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.windows i
    | right i => simpa only [Fin.append_right] using V.windows i
  left := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.left i
    | right i => simpa only [Fin.append_right] using V.left i
  right := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.right i
    | right i => simpa only [Fin.append_right] using V.right i
  slope := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using U.slope i
    | right i => simpa only [Fin.append_right] using V.slope i
  separated := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simpa only [Fin.append_left] using U.separated (show i < j from hij)
      | right j =>
        simpa only [Fin.append_left,Fin.append_right] using h i j
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        change m+i.val < j.val at hij
        omega
      | right j =>
        have h' : i < j := Nat.lt_of_add_lt_add_left hij
        simpa only [Fin.append_right] using V.separated h'

end
end Peak77.WindowData

/-! # Fifteen distinct hyperbolic cycles outside the ellipse -/
namespace Quartic77.Exterior
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false

def certified : Certificates where
  lower := PK77.lower.append Peak77.early
    (fun i j => (PK77.lower_hi i).trans (Peak77.early_lo j))
  upper := PK77.upper
  annulus := Ring77.certified

theorem fifteen :
    (15 : ℕ∞) ≤ {Γ ∈ hyperbolicCycles Concrete.system | ∀ p ∈ Γ, Chart.ellipse p < 0}.encard :=
  count certified

#print axioms fifteen

end
end Quartic77.Exterior
