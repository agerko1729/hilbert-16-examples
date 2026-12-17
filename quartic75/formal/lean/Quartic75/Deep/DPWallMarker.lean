import Quartic75.Deep.DPPanelJet
import Quartic75.Deep.DPWallSize

/-! # Error of the wall boundary terms -/
namespace DeepChord.WallSize
noncomputable section
open Quartic75 Set LateChord.ArcSize
set_option autoImplicit false

theorem marker_error {a b u v j tol : ℝ} (ha : a ∈ band) (hb : b ∈ band)
    (hu : u ∈ turns) (hv : v ∈ turns) (h1 : |a-b| ≤ 100*tol)
    (h2 : |u-v| ≤ 10^5*tol) (h3 : |j-J u| ≤ tol) :
    |j*B a-J v*B b| ≤ 3*10^10*tol := by
  have ht : 0 ≤ tol := (abs_nonneg _).trans h3
  have hx := Step.dist (convex_Icc _ _) (fun t ht => (Bjet ht).step) ha hb
  have hs := Step.dist (convex_Icc _ _) (fun t ht => (Jjet ht).step) hu hv
  have he := (abs_sub_le j (J u) (J v)).trans (add_le_add h3 hs)
  rw [show j*B a-J v*B b = (j-J v)*B a+J v*(B a-B b) by ring]
  exact (plus (prod he (Bjet ha).val) (prod (Jjet hv).val hx)).trans
    (by linarith only [ht,h1,h2])

end
end DeepChord.WallSize
