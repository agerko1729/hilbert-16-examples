import Quartic77.Full.FOPhysicalOrbit
import Quartic77.Full.FOAlpha
import Quartic77.Full.FOClear

/-! # The full central return band of the fixed quartic -/
namespace Full77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {h t : ℝ}

theorem admissible : Admissible :=
  fun s _ hh => ⟨hh,ang_good.clear s hh,alpha_vertical s hh,alpha_tangent s hh⟩

def band : Band field Scalar.launch (Scalar.ret D) := admissible.band D_bounds

theorem mark_energy (hh : h ∈ strip) : |Chart.energy (line.mark h)-(Chart.T+h)| ≤ tiny := by
  have v := admissible 0 h hh
  rw [mark_eq v.Lpos.ne']
  exact v.energy

theorem band_geometry (hh : h ∈ Scalar.launch) (ht : t ∈ Icc 0 (band.segment h hh).T) :
    let p := (band.segment h hh).path t
    Chart.T < Chart.energy p ∧ 0 < Chart.ellipse p ∧ 1/10^51 < Chart.L p ∧
      |Chart.energy p-(Chart.T+h)| ≤ 2*tiny :=
  admissible.band_geometry D_bounds hh ht

#print axioms band
#print axioms band_geometry
end
end Full77.Physical
