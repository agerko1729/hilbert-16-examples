import Quartic77.Upper.Detect.PeakCase
import Quartic77.Upper.Low.Width
import Quartic77.Upper.Exterior.AnnularCapture

/-! Global exhaustion of the exterior by annular and peak launch windows. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Lower77.Box.Lower (atlas)
variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)

include p in
theorem high_capture (hA : atlas.Sound) (hi : 4818/100000 < Real.exp F) :
    Γ ∈ Peak77.traces i := by
  have hh : 130/10000 < Real.exp F := by linarith only [hi]
  obtain ⟨j,hw⟩ := p.sheet hh
  by_cases hr : p.ray.run
  · have he := p.face_index hw hr
    subst j
    exact p.with_ray hA hi hw hr
  obtain ⟨hc,hd⟩ := p.width hr hh hw
  exact False.elim (p.without_ray hA hi hw hr hc (hd (pair_valid (p.used hc).1)))
end Trace

theorem exterior (hA : atlas.Sound) (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
    (hk : ∀ t,K (l.x t) (l.y t) < 0) : Γ ∈ Exterior.regular := by
  obtain ⟨F,h⟩ := route l hp hk
  by_cases hl : F ≤ -5541/1000
  · exact Annular77.Access.regular h.toTrack hl
  obtain ⟨z,i,k,⟨p⟩⟩ := Trace.choose h
  by_cases hu : Real.exp F ≤ 4818/100000
  · exact False.elim (p.middle (le_of_not_ge hl) hu)
  have he := p.high_capture hA (lt_of_not_ge hu)
  cases i
  · exact .inl (.inl he)
  exact .inl (.inr he)
end Detect

end
end Quartic77.Upper
