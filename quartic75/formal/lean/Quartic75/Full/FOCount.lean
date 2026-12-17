import Quartic75.Full.FOPhysical
import Quartic75.Full.FOImages
import Quartic75.Full.FOPeriod
import Quartic75.Full.FOReturnEq

/-! # Sixteen full central cycles from the period enclosure -/
namespace Full75
open Quartic75 Dynamics
set_option autoImplicit false

theorem rescale_control : Rescale.Control :=
  ⟨D_bounds,F_bounds,fun _ hh => nominal_eq hh,fun _ hh => E_vertical 0 hh,fun _ hh => disp_eq hh⟩

theorem sixteen_images_of_evidence (h : Rescale.Evidence) :
    ∃ v : Fin 16 → Set Plane, Function.Injective v ∧ ∀ i, Image i (v i) :=
  central_images Physical.admissible rescale_control h

theorem sixteen_of_evidence (h : Rescale.Evidence) : (16 : ℕ∞) ≤ central.encard := by
  obtain ⟨v,hv,hm⟩ := sixteen_images_of_evidence h
  exact central_count hv hm

#print axioms sixteen_of_evidence
end Full75
