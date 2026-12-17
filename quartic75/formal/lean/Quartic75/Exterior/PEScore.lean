import Quartic75.Exterior.PEScoreTerm
import Quartic75.Exterior.PEPanelEllipse
import Quartic75.Exterior.PEPatch

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Verify
variable {F x R j u b p t c lj lu lb lp lt lc : ℝ}

/-- The endpoint score encloses the exact early peak test. -/
theorem score_error (ht : Window F) (hx : x ∈ Icc (1/10:ℝ) (Z F)) (hr : Ratio F R)
    (hj : Sum jumpC lj j) (hu : Sum (lowC F x) lu u) (hb : Sum (baseC F) lb b)
    (hp : Sum (patchC F) lp p) (hv : Sum topC lt t) (hc : Sum (wallC F) lc c)
    (hm : |lu-(-K (l F))| ≤ tol) :
    |score F R j u b p t c - test F| ≤ 1/10^43 :=
  score_combine ht hx (jump_error ht.good hr hj) hu (base_error ht.good hb)
    (hp.patch_error ht.good) hv hc hm

theorem score_pos (he : |score F R j u b p t c - test F| ≤ 1/10^43)
    (hv : 15/10^43 ≤ score F R j u b p t c) : 1/10^42 < test F := by
  linarith only [(abs_le.mp he).2,hv]

theorem score_neg (he : |score F R j u b p t c - test F| ≤ 1/10^43)
    (hv : score F R j u b p t c ≤ -(15/10^43)) : test F < -(1/10^42) := by
  linarith only [(abs_le.mp he).1,hv]

theorem score_margin {pos : Bool} (he : |score F R j u b p t c - test F| ≤ 1/10^43)
    (hs : if pos then 15/10^43 < score F R j u b p t c else score F R j u b p t c < -15/10^43) :
    if pos then 1/10^42 < test F else test F < -1/10^42 := by
  cases pos
  · change score F R j u b p t c < -15/10^43 at hs
    change test F < -1/10^42
    linarith only [(abs_le.mp he).1,hs]
  · exact score_pos he (le_of_lt hs)

#print axioms score_error

end Verify

end
end PeakEarly
