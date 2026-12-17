import Quartic75.Exterior.EAShapeEst
import Quartic75.Exterior.EAEnergy

/-! # The annular angular charts on the regular band -/
namespace Annular75
noncomputable section
open Set
set_option autoImplicit false

theorem shape_control : Shape.Control where
  val := Energy.ctrl0
  fst j := (Energy.ctrl1 j).val
  snd j := (Energy.ctrl2 j).val

theorem shape_est : Shape.Est := shape_control.est

variable {j b : Bool} {s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

theorem A_close (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |A j true s r - A j false s r| ≤ G^25*tiny := shape_est.A_close hr ha

theorem A_deriv_close (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^25*tiny := shape_est.A_deriv_close hr ha

theorem A_lower (hr : r ∈ rr) (ha : A j b s r ∈ Icc (565/100:ℝ) (hi j)) :
    1/10^7 ≤ d2 (A j b) s r := shape_est.A_lower hr ha

theorem A_bottom (j b : Bool) (s : ℝ) : A j b s (1/10^6) < 565/100 := shape_est.A_bottom j b s

theorem A_top (j b : Bool) (s : ℝ) : hi j < A j b s 6 := shape_est.A_top j b s

#print axioms shape_est

end
end Annular75
