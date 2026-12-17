import Quartic77.Upper.Detect.Capture
import Quartic77.Upper.Exterior.LowerLaunch
import Quartic77.Assembly

/-! Exact exterior count, independent of the central upper bounds. -/
namespace Quartic77.Concrete
open Quartic75.Dynamics Set

/-- A nonconstant periodic orbit in the polynomial plane meeting the exterior at least once. -/
def exteriorImages : Set (Set Plane) :=
  {Γ | PeriodicOrbit system Γ ∧ ∃ p ∈ Γ, Fixed.Chart.ellipse p < 0}

theorem exterior_covered : exteriorImages ⊆ Upper.Exterior.regular := by
  rintro Γ ⟨hΓ,p,hp,hn⟩
  obtain ⟨l⟩ := Upper.chart_loop hΓ
  rcases l.regions hΓ with h | h
  · have he : Upper.xy p ∈ range l.z := l.image_eq.symm ▸ mem_image_of_mem _ hp
    obtain ⟨t,ht⟩ := he
    have hu : 0 < Fixed.Chart.K (l.z t).1 (l.z t).2 := h t
    rw [ht] at hu
    exact (hu.not_gt hn).elim
  exact Upper.Detect.exterior Lower77.Box.Lower.checked l hΓ h

private theorem exterior_subset : exterior ⊆ exteriorImages := by
  intro Γ hΓ
  obtain ⟨z,_,_,_,hz⟩ := hΓ.1.1.1
  have hp : z 0 ∈ Γ := hz ▸ mem_range_self 0
  exact ⟨hΓ.1.1.1,_,hp,hΓ.2 _ hp⟩

theorem exterior_exactly_15 : exteriorImages.encard = 15 :=
  le_antisymm ((encard_le_encard exterior_covered).trans Lower77.Box.Lower.regular)
    (Exterior.fifteen.trans (encard_le_encard exterior_subset))

theorem exterior_eq_hyperbolic : exteriorImages = exterior :=
  ((finite_of_encard_eq_coe (k:=15) exterior_exactly_15).eq_of_subset_of_encard_le' exterior_subset
    (exterior_exactly_15.le.trans Exterior.fifteen)).symm

end Quartic77.Concrete
