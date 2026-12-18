import Quartic77.Upper.Chord.Capture

/-! # Distinct orbit images through a fixed mark coincide -/
namespace Center77.Upper
open Quartic77.Fixed Quartic77.Upper Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
local notation "v" => Quartic77.Concrete.system

def divided := {Γ : Set Plane | PeriodicOrbit v Γ ∧ ∃ l : ChartLoop Γ, ∃ u : ℝ,
  0 < Chart.K (l.x u) (l.y u) ∧ Clear.energy (l.x u) (l.y u) < Chart.T-2*Clear.dec 4000}

def orbitAt (j : Bool) (h : ℝ) : Set Plane :=
  Classical.epsilon (fun Γ => PeriodicOrbit v Γ ∧ (Physical.line j).mark h ∈ Γ)

theorem onlyOrbit {Γ : Set Plane} {j : Bool} {h : ℝ}
    (he : PeriodicOrbit v Γ) (hs : (Physical.line j).mark h ∈ Γ) : orbitAt j h = Γ := by
  have ha : PeriodicOrbit v (orbitAt j h) ∧ (Physical.line j).mark h ∈ orbitAt j h :=
    Classical.epsilon_spec (show ∃ S, PeriodicOrbit v S ∧ (Physical.line j).mark h ∈ S from ⟨Γ,he,hs⟩)
  exact PeriodicOrbit.eq_of_mem field_lipschitz ha.1 he ha.2 hs

def images (j : Bool) := orbitAt j '' {h ∈ Scalar.launch | ret j h = h}

theorem classified : divided ⊆ images false ∪ images true := by
  rintro Γ ⟨he,l,t,hk,hv⟩
  obtain ⟨j,h,hh,hr,hs⟩ := capture he l t hk hv
  have hl : Γ ∈ images j := ⟨h,⟨hh,hr⟩,onlyOrbit he hs⟩
  cases j
  · exact .inl hl
  · exact .inr hl

theorem divided_limit (hb : ∀ j : Bool, {h ∈ Scalar.launch | ret j h = h}.encard ≤ 21) :
    divided.encard ≤ 42 := by
  have hi (j : Bool) : (images j).encard ≤ 21 := (encard_image_le _ _).trans (hb j)
  exact (encard_le_encard classified).trans
    ((encard_union_le _ _).trans (add_le_add (hi false) (hi true)))

end
end Center77.Upper
