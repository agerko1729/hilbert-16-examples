import Quartic77.Full.FORadius
import Quartic77.Full.FORays

/-! # Cartesian coordinates and height of the full ovals -/
namespace Full77.Rays
open Quartic77.Fixed Set Function
noncomputable section
set_option autoImplicit false

theorem Q_eq (r : Rays) (t h : ℝ) : r.Q t h = 1-r.J t*(r.lam t h)^2 := by
  unfold Q U W J Aux.Q
  ring

theorem K_eq (r : Rays) (t h : ℝ) : r.K t h = 1-r.L t*(r.lam t h)^2 := by
  unfold K U W L p q Aux.K
  ring

namespace Regular
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem z_pos : 0 < z (r.C t) h := lt_trans (by norm_num) (Radius.spec (G.C_bounds t) hh).1.1

theorem lam_pos : 0 < r.lam t h := Real.sqrt_pos.mpr (div_pos (G.z_pos t hh) (G.pos t))

theorem lam_sq : (r.lam t h)^2 = z (r.C t) h / r.J t :=
  Real.sq_sqrt (div_nonneg (G.z_pos t hh).le (G.pos t).le)

theorem Q_id : r.Q t h = 1-z (r.C t) h := by
  rw [Q_eq,G.lam_sq t hh,mul_div_cancel₀ _ (G.pos t).ne']

theorem K_id : r.K t h = 1-r.C t*z (r.C t) h := by
  rw [K_eq,G.lam_sq t hh,C]
  ring

theorem QK_bounds : 91/100 < r.Q t h ∧ r.Q t h ≤ 1 ∧ 7/100 < r.K t h ∧ r.K t h ≤ 1 := by
  rw [G.Q_id t hh,G.K_id t hh]
  exact Radius.conics (G.C_bounds t) (Ioo_subset_Icc_self (Radius.spec (G.C_bounds t) hh).1)

theorem Q_pos : 0 < r.Q t h := lt_trans (by norm_num) (G.QK_bounds t hh).1
theorem K_pos : 0 < r.K t h := lt_trans (by norm_num) (G.QK_bounds t hh).2.2.1

theorem den_pos : 0 < r.den t h := add_pos (mul_pos (mul_pos Chart.m_pos (G.pos t)) (G.K_pos t hh))
  (mul_pos (G.L_pos t) (G.Q_pos t hh))

theorem height : Quartic77.Fixed.Dyadic.ChordForm.height (r.U t h) (r.W t h) = Chart.T+h := by
  change Real.log (r.Q t h)+Real.log (r.K t h)/Chart.m = _
  rw [G.Q_id t hh,G.K_id t hh]
  exact (Radius.spec (G.C_bounds t) hh).2

theorem lam_smooth : ContDiffAt ℝ 4 (uncurry r.lam) (t,h) := by
  have hz : ContDiffAt ℝ 4 (fun p : ℝ × ℝ => z (r.C p.1) p.2) (t,h) :=
    (Radius.smooth (G.C_bounds t) hh).comp (f:=fun p : ℝ×ℝ => (r.C p.1,p.2)) (t,h)
      ((G.C_smooth.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
  exact (hz.div (G.J_smooth.comp contDiff_fst).contDiffAt (G.pos t).ne').sqrt
    (div_pos (G.z_pos t hh) (G.pos t)).ne'

theorem U_smooth : ContDiffAt ℝ 4 (uncurry r.U) (t,h) :=
  (G.lam_smooth t hh).mul (G.first.comp contDiff_fst).contDiffAt
theorem W_smooth : ContDiffAt ℝ 4 (uncurry r.W) (t,h) :=
  (G.lam_smooth t hh).mul (G.second.comp contDiff_fst).contDiffAt
theorem x_smooth : ContDiffAt ℝ 4 (uncurry r.x) (t,h) :=
  (contDiffAt_const.mul (G.U_smooth t hh)).add (contDiffAt_const.mul (G.W_smooth t hh))
theorem y_smooth : ContDiffAt ℝ 4 (uncurry r.y) (t,h) :=
  (contDiffAt_const.mul (G.U_smooth t hh)).add (contDiffAt_const.mul (G.W_smooth t hh))
theorem cart_smooth : ContDiffAt ℝ 4 (uncurry r.cart) (t,h) := (G.x_smooth t hh).prodMk (G.y_smooth t hh)
theorem Q_smooth : ContDiffAt ℝ 4 (uncurry r.Q) (t,h) :=
  (contDiffAt_const.sub ((G.U_smooth t hh).pow 2)).sub ((G.W_smooth t hh).pow 2)
theorem K_smooth : ContDiffAt ℝ 4 (uncurry r.K) (t,h) :=
  (contDiffAt_const.sub (contDiffAt_const.mul ((G.U_smooth t hh).pow 2))).sub
    (contDiffAt_const.mul ((G.W_smooth t hh).pow 2))
end Regular
end
end Full77.Rays
