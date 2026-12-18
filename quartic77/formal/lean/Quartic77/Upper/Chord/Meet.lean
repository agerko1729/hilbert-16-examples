import Quartic77.Upper.Full.Segment
import Quartic77.Flow.Central

/-! # Capturing an arbitrary periodic orbit through an angular chart -/
namespace Quartic77.Upper
open Set Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
variable {v : Plane → Plane} {Γ : Set Plane} {c : Segment v}
  {t u s k d : ℝ} {p q : ℝ} {L : Line}

theorem both_ends (h : PeriodicOrbit v Γ) (hv : LocallyLipschitz v)
    {b : Bool} {f : ℝ → Plane}
    (ha : f 0 = L.mark p) (hb : f d = L.mark q)
    (hseg : ∃ c : Segment v, c.path 0 = L.mark (if b then q else p) ∧
      c.path c.T = L.mark (if b then p else q) ∧ c.path '' Ioo 0 c.T = f '' Ioo 0 d)
    (hs : s ∈ Icc 0 d) (hp : f s ∈ Γ) : L.mark p ∈ Γ ∧ L.mark q ∈ Γ := by
  obtain ⟨c,h₀,hT,he⟩ := hseg
  have hl : (0:ℝ) ∈ Icc 0 c.T := ⟨le_rfl,c.time_pos.le⟩
  have hr : c.T ∈ Icc 0 c.T := ⟨c.time_pos.le,le_rfl⟩
  have hm : ∃ t ∈ Icc 0 c.T, c.path t ∈ Γ := by
    rcases hs.1.eq_or_lt with h1|h1
    · rw [←h1,ha] at hp
      cases b
      · exact ⟨0,hl,h₀.symm ▸ hp⟩
      · exact ⟨_,hr,hT.symm ▸ hp⟩
    rcases hs.2.eq_or_lt with h2|h2
    · rw [h2,hb] at hp
      cases b
      · exact ⟨_,hr,hT.symm ▸ hp⟩
      · exact ⟨0,hl,h₀.symm ▸ hp⟩
    have hz : f s ∈ c.path '' Ioo 0 c.T := he.symm ▸ mem_image_of_mem f ⟨h1,h2⟩
    obtain ⟨t,ht,hz⟩ := hz
    exact ⟨t,Ioo_subset_Icc_self ht,hz.symm ▸ hp⟩
  obtain ⟨t,ht,hx⟩ := hm
  have a := segment_subset hv h ht hx _ hl
  have z := segment_subset hv h ht hx _ hr
  rw [h₀] at a
  rw [hT] at z
  cases b
  · exact ⟨a,z⟩
  · exact ⟨z,a⟩

end
end Quartic77.Upper

namespace Center77.Upper
open Quartic77.Upper Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section

theorem fixed_mark {j : Bool} {h : ℝ} {Γ : Set Plane}
    (he : PeriodicOrbit Quartic77.Concrete.system Γ) (hh : h ∈ Scalar.launch)
    (hp : (Physical.line j).mark h ∈ Γ) : ret j h = h := by
  have C := bounds j
  have h₀ := Physical.path_initial C hh
  have hD := Physical.path_terminal C hh
  have hr := both_ends he field_lipschitz h₀ hD (Physical.first_segment C hh)
    (s:=0) ⟨le_rfl,by positivity⟩ (h₀.symm ▸ hp)
  refine line_unique field_lipschitz he (J:=Scalar.strip) ordConnected_Ioo
    (fun _ ht => (Physical.line_regular ht).1.continuousAt.continuousWithinAt)
    (Physical.line_injective j) ?_ (Scalar.mem C hh Scalar.end_time) (Scalar.launch_subset hh)
    hr.2 hp
  intro t ht
  rw [Physical.line,Physical.mark]
  exact Physical.transverse (Physical.radial_neg (Physical.R_valid j 0 ht))

end
end Center77.Upper
