import Quartic77.Full.FOPhysical
import Quartic77.Full.FOImages
import Quartic77.Full.FOPeriod
import Quartic77.Full.FOReturnEq

/-! # Twenty full central cycles from the period enclosure -/
namespace Full77
open Quartic77.Fixed Quartic75.Dynamics
set_option autoImplicit false

theorem rescale_control : Rescale.Control :=
  ⟨D_bounds,F_bounds,fun _ hh => nominal_eq hh,fun _ hh => E_vertical 0 hh,fun _ hh => disp_eq hh⟩

theorem twenty_images_of_evidence (h : Rescale.Evidence) :
    ∃ v : Fin 20 → Set Plane, Function.Injective v ∧ ∀ i, Image i (v i) :=
  central_images Physical.admissible rescale_control h

theorem twenty_of_evidence (h : Rescale.Evidence) : (20 : ℕ∞) ≤ central.encard := by
  obtain ⟨v,hv,hm⟩ := twenty_images_of_evidence h
  exact central_count hv hm

#print axioms twenty_of_evidence
end Full77
