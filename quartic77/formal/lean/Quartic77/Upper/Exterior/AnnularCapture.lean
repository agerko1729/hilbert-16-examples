import Quartic77.Upper.Exterior.AnnularAccess
import Quartic77.Upper.Chord.Meet

/-! # Every low exterior periodic image lies in one of the two annular families -/
namespace Annular77.Access
open Quartic77.Fixed Quartic77.Upper Quartic75.Dynamics Set
open Detect (Spot Track)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {Γ : Set Plane} {h s F x y : ℝ} {l : ChartLoop Γ}

theorem capture (hp : PeriodicOrbit field Γ) (hh : h ∈ Scalar.launch j)
    (hs : s ∈ Icc 0 (2*Real.pi)) (hm : Physical.path j h s ∈ Γ) : Γ ∈ traces j := by
  let C := bounds j
  let B := Physical.band C
  have hv := both_ends hp field_lipschitz (b:=false) (Physical.path_initial C hh)
    (Physical.path_terminal C hh) (Physical.first_segment C hh) hs hm
  have hf : Scalar.ret (H j) h = h := by
    refine line_unique field_lipschitz hp (J:=Scalar.strip j) ordConnected_Ioo
      (fun _ ht => (Physical.line_regular ht).1.continuousAt.continuousWithinAt)
      (Physical.line_injective j) ?_ (Scalar.mem C hh Scalar.end_time) (Scalar.launch_subset hh) hv.2 hv.1
    intro t ht
    rw [Physical.line_mark ht]
    have hr := Physical.R_valid 0 ht
    exact Physical.transverse hr.inside (Physical.radial_pos hr)
  exact ⟨h,hh,hf,band_trace field_lipschitz hp B hh hf hv.1⟩

theorem point_capture (ht : PeriodicOrbit field Γ) (hm : Aux.fromPlane (x,y) ∈ Γ)
    (hp : Spot F x y) (he : F ≤ -5541/1000) (hj : 0 < sgn j*Aux.L y) : Γ ∈ traces j := by
  obtain ⟨h,hh,s,hs,hq⟩ := catches hp he hj
  exact capture ht hh hs (hq.symm ▸ hm)

theorem low (ht : Track l F) (he : F ≤ -5541/1000) : Γ ∈ traces false ∪ traces true := by
  rcases lt_or_gt_of_ne (l.off 0) with hn|hn
  · exact .inl (point_capture ht.periodic (l.back 0) (ht.point 0) he (by simpa [sgn] using hn))
  · exact .inr (point_capture ht.periodic (l.back 0) (ht.point 0) he (by simpa [sgn] using hn))

theorem regular (ht : Track l F) (he : F ≤ -5541/1000) : Γ ∈ Quartic77.Upper.Exterior.regular :=
  .inr (low ht he)

end
end Annular77.Access
