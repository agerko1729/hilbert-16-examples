import Quartic77.Full.FOAlphaBase
import Quartic77.Full.FODriveCtrl

/-! # The angle cannot stop on the full-oval chart -/
namespace Full77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
variable (t : ℝ) {h : ℝ} (hh : h ∈ strip)
include hh

theorem alpha_vertical : 0 < Aux.alpha (x t h) (y t h) (d2 x t h) (d2 y t h) := by
  have hd : d2 x t h = ang.dx true t h := ang_good.x_2 t (strip_band hh)
  have he : d2 y t h = ang.dy true t h := ang_good.y_2 t (strip_band hh)
  rw [hd,he,alpha_coeff true t hh (factor_pos t hh).ne']
  exact mul_pos (mul_pos (ang_good.ab_pos t (strip_band hh)) (factor_pos t hh)) (denom_pos t hh)

theorem alpha_tangent :
    Aux.alpha (x t h) (y t h) (d1 x t h+d2 x t h*(eps*D true t h))
      (d1 y t h+d2 y t h*(eps*D true t h)) = 0 := by
  have h1 : d1 x t h = ang.dx false t h := ang_good.x_1 t (strip_band hh)
  have h2 : d1 y t h = ang.dy false t h := ang_good.y_1 t (strip_band hh)
  have h3 : d2 x t h = ang.dx true t h := ang_good.x_2 t (strip_band hh)
  have h4 : d2 y t h = ang.dy true t h := ang_good.y_2 t (strip_band hh)
  have he (a b c d e : ℝ) : Aux.alpha (x t h) (y t h) (a+c*e) (b+d*e) =
      Aux.alpha (x t h) (y t h) a b+Aux.alpha (x t h) (y t h) c d*e := by
    simp only [Aux.alpha_linear]
    ring
  rw [h1,h2,h3,h4,he,alpha_coeff false t hh (factor_pos t hh).ne',alpha_coeff true t hh (factor_pos t hh).ne']
  change ang.ab t h*factor true t h*(0-eps*drive false true t h)+
    ang.ab t h*factor true t h*denom true t h*(eps*D true t h)=0
  rw [D]
  field_simp [(denom_pos t hh).ne']
  ring

end
end Full77
