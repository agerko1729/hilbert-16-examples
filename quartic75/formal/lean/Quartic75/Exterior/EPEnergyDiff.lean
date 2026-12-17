import Quartic75.Exterior.EPEnergyOpen
import Quartic75.Exterior.EPCoords

/-! # Regularity of the clipped deficit on the peak tiles -/
namespace Peak75.Energy
noncomputable section
open Function Filter
open scoped Topology
set_option autoImplicit false
variable {j b : Bool} {v u : ℝ}

theorem smooth (h : tile j v u) : ContDiffAt ℝ 2 (uncurry (B j b)) (v,u) := by
  obtain ⟨hq,hk,hl⟩ := Coords.inside (b:=b) h
  exact smooth_aux h.1 (lt_of_lt_of_le (by norm_num) (Coords.wSq_lower h)) hq hk hl

theorem unclip (h : tile j v u) :
    uncurry (raw j b) =ᶠ[𝓝 (v,u)] uncurry (B j b) := by
  obtain ⟨hq,hk,hl⟩ := Coords.inside (b:=b) h
  exact unclip_aux h.1 hq hk hl
    (J_smooth h.1.le (lt_of_lt_of_le (by norm_num) (Coords.wSq_lower h))).continuousAt

#print axioms smooth
end
end Peak75.Energy
