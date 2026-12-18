import Quartic77.Full.FORealReach
import Quartic77.Full.FORealAxis

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Full77.ArcSize
namespace Reach
variable {κ t i w : ℝ} {v u : ℝ → ℝ} (r : Reach κ t i w v u) (hw : |deriv u w| ≤ 1/10^26)
include r hw

private theorem rate {a : ℝ} (ha : |a| ≤ 4) :
    |deriv (fun z => 1-Coeff.sq (u z)*a) w| ≤ 1/10^24 := by
  have hg := r.radius.right.hasDerivAt
  have h : HasDerivAt (fun z => 1-Coeff.sq (u z)*a)
      (-((deriv u w*u w+u w*deriv u w)*a)) w := ((hg.mul hg).mul_const a).const_sub 1
  rw [h.deriv,abs_neg]
  exact (prod (plus (prod hw r.radius.val.right) (prod r.radius.val.right hw)) ha).trans (by norm_num)

theorem qr : |deriv (fun z => coeff.Q t (u z)) w| ≤ 1/10^24 :=
  r.rate hw ((J_abs r.x).trans (by norm_num))
theorem kr : |deriv (fun z => coeff.K t (u z)) w| ≤ 1/10^24 := r.rate hw (L_abs r.x)
theorem denr : |deriv (fun z => coeff.den t (u z)) w| ≤ 1/10^20 := by
  have hd := (r.km.right.hasDerivAt.const_mul (coeff.m*coeff.J t)).add
    (r.qm.right.hasDerivAt.const_mul (coeff.L t))
  change HasDerivAt (fun z => coeff.den t (u z)) _ w at hd
  rw [hd.deriv]
  exact (plus (prod (prod m_abs (J_abs r.x)) (r.kr hw)) (prod (L_abs r.x) (r.qr hw))).trans (by norm_num)
theorem yr : |deriv (fun z => coeff.Y t (u z)) w| ≤ 2/10^26 := by
  have h := r.radius.right.hasDerivAt
  have hd := ((h.mul_const (coeff.B2 t)).const_mul coeff.c).sub
    ((h.mul_const (coeff.B1 t)).const_mul coeff.e)
  change HasDerivAt (fun z => coeff.Y t (u z)) _ w at hd
  rw [hd.deriv]
  exact (minus (prod c_abs (prod hw (B_abs r.x).2)) (prod e_abs (prod hw (B_abs r.x).1))).trans (by norm_num)
theorem dr : |deriv (fun z => coeff.D t (u z)) w| ≤ 1/10^24 := by
  have h := r.ym.right.hasDerivAt
  have hd := (h.mul h).const_sub (Coeff.sq coeff.d)
  change HasDerivAt (fun z => coeff.D t (u z)) _ w at hd
  rw [hd.deriv,abs_neg]
  exact (plus (prod (r.yr hw) r.ym.val.right) (prod r.ym.val.right (r.yr hw))).trans (by norm_num)

variable {a : ℝ} (hh : a ∈ band) (he : u w = rat.lam t a)
include hh he

theorem qDen : Den 2 1 (fun z => coeff.Q t (u z)) w := by
  apply Den.of_bounds (by norm_num) (by norm_num) r.qm.right _ ((r.qr hw).trans (by norm_num))
  change 1/2 ≤ coeff.Q t (u w)
  rw [he,Q_true]
  linarith only [(rat_good.QK_bounds t hh).1]
theorem kDen : Den 15 1 (fun z => coeff.K t (u z)) w := by
  apply Den.of_bounds (by norm_num) (by norm_num) r.km.right _ ((r.kr hw).trans (by norm_num))
  change 1/15 ≤ coeff.K t (u w)
  rw [he,K_true]
  linarith only [(rat_good.QK_bounds t hh).2.2.1]
theorem denDen : Den 1 1 (fun z => coeff.den t (u z)) w := by
  apply Den.of_bounds (by norm_num) (by norm_num) r.denm.right _ ((r.denr hw).trans (by norm_num))
  change 1/1 ≤ coeff.den t (u w)
  rw [he,den_eq,Q_true,K_true]
  have hJ := (J_range r.x).1
  rw [J_eq] at hJ
  have hm : (500:ℝ) ≤ Chart.m := by linarith only [Chart.m_bounds.1]
  have hk := mul_le_mul (mul_le_mul hm hJ (by norm_num) Chart.m_pos.le)
    (rat_good.QK_bounds t hh).2.2.1.le (by norm_num) (mul_nonneg Chart.m_pos.le (rat_good.pos t).le)
  linarith only [hk,mul_pos (rat_good.L_pos t) (rat_good.Q_pos t hh)]

end Reach
end CertReal

end
end Full77
