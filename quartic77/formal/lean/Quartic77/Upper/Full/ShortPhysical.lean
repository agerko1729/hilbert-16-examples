import Quartic77.Upper.Full.Invert
import Quartic77.Upper.Full.Capture
import Quartic77.Upper.Lift

/-! Exact count for the periodic orbits passing through a short uncut level.
The hypothesis is local to a single point of the orbit. -/
namespace Full77.Upper
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {Γ : Set Plane} {p : Plane}

theorem short_orbit (hΓ : PeriodicOrbit field Γ) (hp : p∈Γ)
    (hQ : 0 < Chart.Q (Aux.toPlane p).1 (Aux.toPlane p).2)
    (hK : 0 < Chart.K (Aux.toPlane p).1 (Aux.toPlane p).2)
    (hh : height (Aux.toPlane p).1 (Aux.toPlane p).2 ∈ near) : Γ ∈ found := by
  have hg := strip_band (Scalar.launch_subset (pad_launch (near_pad hh)))
  obtain ⟨s,hs,he⟩ := invert hQ hK rfl hg
  refine ray_capture hΓ hs hh ?_
  rw [Physical.location,he,Aux.from_to _ (Quartic77.Upper.confined hΓ hp).1]
  exact hp

theorem found_exact : found.encard=20 := by
  refine le_antisymm found_count ?_
  obtain ⟨v,hi,hv⟩ := twenty_images_of_evidence period_checked
  have hm : range v ⊆ found := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨h,hh,hp,_⟩ := (hv i).window
    exact ⟨(hv i).mem.1.1.1,h,⟨fixed_small hh,hh.fixed⟩,hp⟩
  have he := encard_le_encard hm
  rw [←image_univ,hi.encard_image,encard_univ] at he
  simpa using he

#print axioms short_orbit
#print axioms found_exact
end
end Full77.Upper
