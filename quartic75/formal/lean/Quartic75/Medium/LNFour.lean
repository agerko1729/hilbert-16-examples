import Quartic75.Medium.LNFourBase
import Quartic75.Medium.LNNominal
import Quartic75.Medium.LNPhysical
import Quartic75.Medium.LNCompare

/-! # Four hyperbolic cycles below the cut in the fixed rational quartic -/

namespace Mid75
noncomputable section
open Quartic75 Dynamics Set
set_option autoImplicit false

/-- Each image is the trace corresponding to the unique fixed point
    of the physical return in one scaled deficit window. -/
theorem four_images (W : WindowData) :
    ∃ w : Fin 4 → Set Plane, Function.Injective w ∧ ∀ j, CutImage W false j (w j) ∧
      ∃ q, ∃ hq : Scalar.Fixed W H j q, w j = ((Physical.band bounds).segment q hq.mem).trace := by
  exact cut_images W bounds (fun _ hx => Nominal.period hx) (Physical.band bounds) false
    (fun _ hx => Physical.mark_energy (Scalar.launch_subset hx))
    (fun _ hx _ ht => Physical.band_side bounds hx ht)
    (fun _ hx _ ht => Physical.band_energy bounds hx ht)
    (fun _ hx => Physical.band_near_cut bounds hx)

theorem four (W : WindowData) : (4 : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨w,hw,hm⟩ := four_images W
  exact trace_count hw (fun j => (hm j).1.cycle)

#print axioms four_images
#print axioms four

end
end Mid75

