import Quartic75.Exterior.EPPolarInv
import Quartic75.Exterior.EPShape

/-! # The inverse radius on either negative-level component -/
namespace Peak75
noncomputable section
open Real Function Set
set_option autoImplicit false
variable {j b : Bool} {s r h h' : ℝ}
local notation "J" => Icc (1/10^6:ℝ) 6
local notation "H" => Ioo (4/10^6:ℝ) (hi j)

theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  shape_est.A_smooth hr ha

theorem A_r (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*cos s +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY j b (Y s r)*sin s :=
  A_r_of_tile (shape_est.A_tile hr ha)

theorem A_s (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-r*sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY j b (Y s r)*(r*cos s) :=
  A_s_of_tile (shape_est.A_tile hr ha)

theorem R_mem (hh : h ∈ H) : R j b s h ∈ Ioo (1/10^6:ℝ) 6 :=
  shape_est.R_mem hh

theorem A_R (hh : h ∈ H) : A j b s (R j b s h) = h :=
  shape_est.A_R hh

theorem R_unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r :=
  shape_est.R_unique hh hr he

theorem R_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) :=
  shape_est.R_smooth hh

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H) (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R j b x (h x))
      ((h'-d1 (A j b) s (R j b s (h s))) / d2 (A j b) s (R j b s (h s))) s :=
  shape_est.R_along hh hd

theorem R_s (hh : h ∈ H) :
    HasDerivAt (fun x => R j b x h) (-d1 (A j b) s (R j b s h) / d2 (A j b) s (R j b s h)) s :=
  shape_est.R_s hh

theorem R_h (hh : h ∈ H) : HasDerivAt (R j b s) (d2 (A j b) s (R j b s h))⁻¹ h :=
  shape_est.R_h hh

theorem R_tile' (hh : h ∈ H) (b' : Bool) : tile j (V s (R j b s h)) (X j b' s (R j b s h)) :=
  shape_est.R_tile' hh b'

theorem R_tile (hh : h ∈ H) : tile j (V s (R j b s h)) (X j b s (R j b s h)) :=
  shape_est.R_tile hh

theorem R_lower (hh : h ∈ H) : 1/10^7 ≤ d2 (A j b) s (R j b s h) :=
  shape_est.R_lower hh

theorem R_A_smooth (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) :=
  shape_est.R_A_smooth hh

theorem R_lip (hh : h ∈ H) (hh' : h' ∈ H) :
    |R j b s h - R j b s h'| ≤ 10^7 * |h-h'| :=
  shape_est.R_lip hh hh'

theorem R_close (hh : h ∈ H) (hh' : h' ∈ H) (hd : |h-h'| ≤ tiny) :
    |R j true s h - R j false s h'| ≤ G^26*tiny :=
  shape_est.R_close hh hh' hd

local notation "ρ" => R j b s h
theorem R_A_r (hh : h ∈ H) :
    d2 (A j b) s ρ = d1 (B j b) (V s ρ) (X j b s ρ)*cos s +
      d2 (B j b) (V s ρ) (X j b s ρ)*Xr j b s ρ + depthY j b (Y s ρ)*sin s :=
  A_r_of_tile (R_tile hh)

theorem R_A_s (hh : h ∈ H) :
    d1 (A j b) s ρ = d1 (B j b) (V s ρ) (X j b s ρ)*(-ρ*sin s) +
      d2 (B j b) (V s ρ) (X j b s ρ)*Xs j b s ρ + depthY j b (Y s ρ)*(ρ*cos s) :=
  A_s_of_tile (R_tile hh)

#print axioms R_unique
#print axioms R_smooth
#print axioms R_close

end
end Peak75
