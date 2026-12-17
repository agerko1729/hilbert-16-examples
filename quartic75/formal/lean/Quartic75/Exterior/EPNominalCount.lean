import Quartic75.Exterior.EPImages
import Quartic75.Exterior.EPCompare

/-! # Distinct hyperbolic images from windows on both peaks -/
namespace Peak75
open Quartic75 Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {m n : ℕ}

theorem Nominal.smooth {j : Bool} {h : ℝ} (hh : h ∈ Scalar.launch j) :
    ContDiffAt ℝ 1 (Nominal.test j) h := by
  apply (Scalar.nominal_smooth (bounds j) hh).congr_of_eventuallyEq
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh)
    (fun _ hx => (Nominal.period (Scalar.launch_subset hx)).symm)

theorem images_of_windows (V : Center75.WindowData 11)
    (L : WindowData false m) (U : WindowData true n) :
    ∃ v : Index m n → Set Plane, Function.Injective v ∧ ∀ i, Image V L U i (v i) :=
  images_of_bounds V bounds L U

theorem count_of_windows (V : Center75.WindowData 11)
    (L : WindowData false m) (U : WindowData true n) :
    (↑(44+m+n) : ℕ∞) ≤ (hyperbolicCycles field).encard := by
  obtain ⟨v,hv,hm⟩ := images_of_windows V L U
  exact count_images hv hm

#print axioms Nominal.smooth
#print axioms count_of_windows
end
end Peak75

