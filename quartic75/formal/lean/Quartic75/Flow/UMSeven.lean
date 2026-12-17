import Quartic75.Flow.LMSevenBase
import Quartic75.Flow.UMNominal
import Quartic75.Flow.UMPhysical
import Quartic75.Flow.UMCompare

/-! # Seven hyperbolic cycles above the cut in the fixed rational quartic -/

namespace Cap75.Upper
noncomputable section
open Quartic75 Dynamics Set
set_option autoImplicit false

/-- Each image is the trace corresponding to the unique fixed point
    of the physical return in one scaled deficit window. -/
theorem seven_images :
    ∃ w : Fin 7 → Set Plane, Function.Injective w ∧ ∀ j, CutImage true j (w j) ∧
      ∃ q, ∃ hq : Scalar.Fixed H j q, w j = ((Physical.band bounds).segment q hq.mem).trace := by
  exact cut_images bounds (fun _ hx => Nominal.period hx) (Physical.band bounds) true
    (fun _ hx => Physical.mark_energy (Scalar.launch_subset hx))
    (fun _ hx _ ht => Physical.band_side bounds hx ht)
    (fun _ hx _ ht => Physical.band_energy bounds hx ht)
    (fun _ hx => Physical.band_near_cut bounds hx)

theorem seven : (7 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨w,hw,hm⟩ := seven_images
  exact trace_count hw (fun j => (hm j).1.cycle)

#print axioms seven_images
#print axioms seven

end
end Cap75.Upper

