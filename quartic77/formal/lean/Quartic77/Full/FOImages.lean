import Quartic77.Full.FORegular
import Quartic77.Full.FOPhysicalOrbit
import Quartic77.Full.FORegion
import Quartic77.Exterior.PeakWindow
import Quartic75.DynamicsGeometry

/-! # Isolated hyperbolic cycles on the full central ovals -/
namespace Full77
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false

structure Image (i : Fin 20) (Γ : Set Plane) : Prop where
  mem : Γ ∈ central
  clearance : ∀ p ∈ Γ, 1/10^51 < Chart.L p
  window : ∃ h, Rescale.Fixed i h ∧ Physical.line.mark h ∈ Γ ∧
    ∀ p ∈ Γ, |Chart.energy p-(Chart.T+h)| ≤ 2*tiny

theorem central_images (P : Physical.Admissible) (C : Rescale.Control) (A : Rescale.Evidence) :
    ∃ v : Fin 20 → Set Plane, Function.Injective v ∧ ∀ i, Image i (v i) := by
  obtain ⟨q,hq,hf⟩ := C.fixed_points A
  let B := P.band C.flow
  obtain ⟨v,hv,hm⟩ := Peak77.band_traces B q hq.injective (fun i =>
    ⟨(hf i).mem,(hf i).fixed,_,(hf i).strict,(hf i).pos,(hf i).ne⟩)
  refine ⟨v,hv,?_⟩
  intro i
  obtain ⟨hcycle,heq⟩ := hm i
  have hp (p : Plane) (hh : p ∈ v i) : Chart.T < Chart.energy p ∧ 0 < Chart.ellipse p ∧
      1/10^51 < Chart.L p ∧ |Chart.energy p-(Chart.T+q i)| ≤ 2*tiny := by
    rw [heq] at hh
    obtain ⟨t,ht,rfl⟩ := hh
    exact P.band_geometry C.flow (hf i).mem (Ico_subset_Icc_self ht)
  have hi : Physical.line.mark (q i) ∈ v i := heq.symm ▸ B.mark_mem (hf i).mem (hf i).fixed
  exact ⟨⟨hcycle,fun p hh => ⟨(hp p hh).1,(hp p hh).2.1⟩⟩, fun p hh => (hp p hh).2.2.1,
    q i,hf i,hi,fun p hh => (hp p hh).2.2.2⟩

theorem central_disjoint {v : Fin 20 → Set Plane} (hv : Function.Injective v)
    (hm : ∀ i, Image i (v i)) {i j : Fin 20} (hn : i ≠ j) : Disjoint (v i) (v j) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hn (hv (PeriodicOrbit.eq_of_mem Quartic77.Concrete.system_lipschitz (hm i).mem.1.1.1 (hm j).mem.1.1.1 hp hq))

theorem central_count {v : Fin 20 → Set Plane} (hv : Function.Injective v) (hm : ∀ i, Image i (v i)) :
    (20 : ℕ∞) ≤ central.encard := by
  have hs : range v ⊆ central := by
    rintro _ ⟨i,rfl⟩
    exact (hm i).mem
  simpa using hv.encard_range.trans (encard_le_encard hs)

#print axioms central_images
#print axioms central_disjoint
#print axioms central_count
end
end Full77
