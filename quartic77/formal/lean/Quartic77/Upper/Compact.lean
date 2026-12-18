import Quartic75.DynamicsSegment
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! An extremum on the closed part of a periodic orbit suffices for a barrier argument. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {v : Plane → Plane} {Γ S : Set Plane} {z : Plane}

theorem path_through (h : PeriodicOrbit v Γ) (hz : z ∈ Γ) (c : ℝ) :
    ∃ w : ℝ → Plane, w 0 = z ∧ range w ⊆ Γ ∧ HasDerivAt w (c • v z) 0 := by
  obtain ⟨p,hp,_,_,hr⟩ := h
  obtain ⟨t,ht⟩ := hr.symm ▸ hz
  let a := fun x : ℝ => t+c*x
  have ha : a 0 = t := by simp [a]
  have da : HasDerivAt a c 0 := by
    simpa [a] using ((hasDerivAt_id (0:ℝ)).const_mul c).const_add t
  have du : HasDerivAt p (v z) (a 0) := by rw [ha,←ht];exact hp t
  refine ⟨p ∘ a,by simp [ha,ht],?_,du.scomp 0 da⟩
  rintro _ ⟨r,rfl⟩
  exact hr ▸ mem_range_self (a r)

theorem rises {w : ℝ → ℝ} {v : ℝ} (h : HasDerivAt w v 0) (hv : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), w 0 < w t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hv),self_mem_nhdsWithin]
    with t ht pt
  rw [zero_add,smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 < t from pt).le))

/-- A compact orbit cannot meet a closed set on which every point of the orbit
has a successor in the set with strictly larger `f`. -/
theorem excludes (h : PeriodicOrbit v Γ) (hs : IsClosed S) {f : Plane → ℝ} (hf : Continuous f)
    (ha : ∀ z ∈ Γ, z ∈ S → ∃ y ∈ Γ, y ∈ S ∧ f z < f y) : Disjoint Γ S := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,⟨ha₁,ha₂⟩,hm⟩ := (h.isCompact.inter_right hs).exists_isMaxOn
    (show (Γ ∩ S).Nonempty from ⟨z,hz,hz'⟩) hf.continuousOn
  obtain ⟨y,hy₁,hy₂,hy⟩ := ha a ha₁ ha₂
  exact hy.not_ge (hm ⟨hy₁,hy₂⟩)

end
end Quartic77.Upper
