import Quartic75.Medium.UNShapeEst
import Quartic75.Medium.UNEnergy

/-! # The upper radial chart on the specified height band -/
namespace Mid75.Upper
noncomputable section
open Real Set
set_option autoImplicit false

theorem shape_est : Shape.Est where
  smooth := fun h => Energy.smooth h
  continuous := Energy.continuous
  sublevel := fun h => Energy.B_tile h
  center := fun hx hl hu => Energy.B_center hx hl hu
  wall := fun h => Energy.B_wall h
  support := fun h hu hv => Energy.B_support h hu hv
  val := Energy.ctrl0
  fst := Energy.ctrl1.val
  snd := Energy.ctrl2.val

variable {b : Bool} {s r : ℝ}
local notation "J" => Icc (1/100:ℝ) 6
local notation "X" => r * sin s
local notation "Y" => 63/100+r*cos s

theorem A_tile_small (hr : r ∈ J) (ha : A b s r ≤ 41) :
    (point X (stretch b Y)).1^2 + (point X (stretch b Y)).2^2 ≤ 74/1000 :=
  shape_est.A_tile_small hr ha

theorem A_tile' (hr : r ∈ J) (ha : A b s r ≤ 41) (b' : Bool) : tile X (stretch b' Y) :=
  shape_est.A_tile' hr ha b'

theorem A_tile (hr : r ∈ J) (ha : A b s r ≤ 41) : tile X (stretch b Y) :=
  shape_est.A_tile hr ha

theorem A_close (hr : r ∈ J) (ha : A b s r ≤ 41) :
    |A true s r - A false s r| ≤ 10^140*tiny :=
  shape_est.A_close hr ha

theorem A_deriv_close (hr : r ∈ J) (ha : A b s r ≤ 41) :
    |d2 (A true) s r - d2 (A false) s r| ≤ 10^140*tiny :=
  shape_est.A_deriv_close hr ha

theorem A_lower (hr : r ∈ J) (ha : A b s r ∈ Icc (1/2000:ℝ) 41) :
    1/10^6 ≤ d2 (A b) s r :=
  shape_est.A_lower hr ha

theorem A_bottom (b : Bool) (s : ℝ) : A b s (1/100) < 0 :=
  shape_est.A_bottom b s

theorem A_top (b : Bool) (s : ℝ) : 41 < A b s 6 :=
  shape_est.A_top b s

end
end Mid75.Upper
