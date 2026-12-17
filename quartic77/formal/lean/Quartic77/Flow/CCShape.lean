import Quartic77.Flow.CCShapeEst
import Quartic77.Flow.CCEnergy

/-! # The central radial chart on the specified height band -/
namespace Center77
noncomputable section
open Real Set
set_option autoImplicit false

theorem shape_est : Shape.Est where
  above := fun hx hl hu => Energy.B_bottom_above hx hl hu
  below := fun hx hl hu => Energy.B_bottom_below hx hl hu
  wall := fun h => Energy.B_wall h
  support := fun h hu hv => Energy.B_support h hu hv
  val := Energy.ctrl0
  fst := fun j => (Energy.ctrl1 j).val
  snd := fun j => (Energy.ctrl2 j).val

variable {j b : Bool} {s r : ℝ}
local notation "J" => Icc (1/10^42:ℝ) 6

theorem A_close (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    |A j true s r - A j false s r| ≤ G^16*tiny :=
  shape_est.A_close hr ha

theorem A_deriv_close (hr : r ∈ J) (ha : A j b s r ≤ 34) :
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^16*tiny :=
  shape_est.A_deriv_close hr ha

theorem A_lower (hr : r ∈ J) (ha : A j b s r ∈ Icc (1/(2*10^37):ℝ) 34) :
    1/10^40 ≤ d2 (A j b) s r :=
  shape_est.A_lower hr ha

theorem A_bottom (j b : Bool) (s : ℝ) : A j b s (1/10^42) < 1/(2*10^37) :=
  shape_est.A_bottom j b s

theorem A_top (j b : Bool) (s : ℝ) : 34 < A j b s 6 :=
  shape_est.A_top j b s

end
end Center77
