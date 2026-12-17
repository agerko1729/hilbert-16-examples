import Quartic75.Exterior.PKCurvature
import Quartic75.Exterior.PKPairs
import Quartic75.Exterior.PKAnchor
import Quartic75.Exterior.PKWall
import Quartic75.Exterior.PKIntegral

/-! # Analytic bounds for the peak windows -/
namespace PKChord
noncomputable section
set_option autoImplicit false

theorem analysis : Analysis where
  curvature := curvature_of_control
    (fun _ ht => ⟨ht.wall_der,ht.wall_der2,ht.wall_bound⟩)
    (fun j _ ht => ⟨ht.arc_der j,ht.arc_der2 j,ht.arc_bound j⟩)
  extend := fun P hx => P.window hx

#print axioms analysis
end
end PKChord

