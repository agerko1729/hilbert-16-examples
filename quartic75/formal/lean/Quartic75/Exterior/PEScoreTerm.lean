import Quartic75.Exterior.PEScoreBase
import Quartic75.Exterior.PELow
import Quartic75.Exterior.PEReduction
import Quartic75.Exterior.PEReference
import Quartic75.Exterior.PEWall
import Quartic75.Exterior.PESumWall
import Quartic75.Exterior.PECrest

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Verify
variable {F x R j u b p t c lu lt lc : ℝ}

theorem score_combine (ht : Window F) (hx : x ∈ Icc (1/10:ℝ) (Z F))
    (hj : |(B (epX true)+j)*R/(-K (l F))-jump F| ≤ 1/10^49)
    (hu : Sum (lowC F x) lu u) (hb : |b/(-K (l F))-base F| ≤ 1/10^49)
    (hp : |p-patch F| ≤ 1/10^49)
    (hv : Sum topC lt t) (hc : Sum (wallC F) lc c)
    (hm : |lu-(-K (l F))| ≤ tol) :
    |score F R j u b p t c - test F| ≤ 1/10^43 := by
  have hg := ht.good
  have h₁ := abs_le.mp hj
  have h₂ := abs_le.mp (hu.low_error hg hx hm)
  have h₃ := abs_le.mp hb
  have h₄ := abs_le.mp hp
  have h₅ := abs_le.mp hv.top
  have h₆ := abs_le.mp (hc.wall hg)
  have h₇ := abs_le.mp hg.crest_error
  have h₈ := abs_le.mp ht.wall_err
  have h₉ := abs_le.mp ht.ref_error
  rw [score,hg.test_eq,body,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,
    h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2,h₈.1,h₈.2,h₉.1,h₉.2]

end Verify

end
end PeakEarly
