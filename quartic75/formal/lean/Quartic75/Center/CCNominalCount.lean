import Quartic75.Center.CCNominal
import Quartic75.Center.CCPhysical
import Quartic75.Center.CCCompare
import Quartic75.Center.CCNominalJoin

/-!
# Additional central cycles from a single set of signed windows

The same nominal function controls the lower and upper returns.
No agreement of their actual fixed points in energy is required.
-/

namespace Center75
noncomputable section
open Quartic75 Dynamics Set Filter
open scoped Topology
set_option autoImplicit false
variable {n : ℕ}

theorem Nominal.smooth {h : ℝ} (hh : h ∈ Scalar.launch) : ContDiffAt ℝ 1 Nominal.test h := by
  apply (Scalar.nominal_smooth (bounds false) hh).congr_of_eventuallyEq
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ hx => (Nominal.period false hx).symm)

theorem side_images (W : WindowData n) (j : Bool) :
    ∃ w : Fin n → Set Plane, Function.Injective w ∧ ∀ i, CutImage W j i (w i) ∧
      ∃ q, ∃ hq : Scalar.Fixed W (H j) i q,
        w i = ((Physical.band (bounds j)).segment q hq.mem).trace := by
  exact cut_images W (bounds j) (fun _ hx => Nominal.period j hx) (Physical.band (bounds j)) j
    (fun _ hx => Physical.mark_energy (j:=j) (Scalar.launch_subset hx))
    (fun _ hx _ ht => Physical.band_side (bounds j) hx ht)
    (fun _ hx _ ht => Physical.band_energy (bounds j) hx ht)
    (fun _ hx => Physical.band_near_cut (bounds j) hx)

theorem both_images (W : WindowData n) :
    ∃ w : Bool × Fin n → Set Plane, Function.Injective w ∧
      ∀ i, CutImage W i.1 i.2 (w i) := by
  obtain ⟨u,hu,hl⟩ := side_images W false
  obtain ⟨v,hv,hr⟩ := side_images W true
  let w := fun i : Bool × Fin n => if i.1 then v i.2 else u i.2
  refine ⟨w,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c
    · exact congrArg (Prod.mk false) (hu he)
    · exact ((hl i).1.different (hr j).1 he).elim
    · exact ((hl j).1.different (hr i).1 he.symm).elim
    · exact congrArg (Prod.mk true) (hv he)
  · rintro ⟨b,i⟩
    cases b
    · exact (hl i).1
    · exact (hr i).1

theorem images_of_windows (W : WindowData n) :
    ∃ w : Index n → Set Plane, Function.Injective w ∧ ∀ i, Image W i (w i) := by
  obtain ⟨w,hw,hm⟩ := both_images W
  exact join_images hw hm

theorem count_of_windows (W : WindowData n) :
    (↑(22+2*n) : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨w,hw,hm⟩ := images_of_windows W
  exact count_images hw hm

#print axioms Nominal.smooth
#print axioms count_of_windows
end
end Center75

