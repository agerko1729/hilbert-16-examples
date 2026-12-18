import Quartic77.Upper.Full.BoundsRadius
import Quartic77.Full.FORealNum

/-! Radial and angular velocities compared to the unperturbed level. -/
namespace Whole77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem B₁_size (t : ℝ) : |ang.B₁ t| ≤ 1 := by
  have ht := ang_J t
  unfold Rays.J at ht
  rw [abs_le]
  constructor <;> nlinarith only [ht,J0_bounds.2,sq_nonneg (ang.B₂ t)]
theorem B₂_size (t : ℝ) : |ang.B₂ t| ≤ 1 := by
  have ht := ang_J t
  unfold Rays.J at ht
  rw [abs_le]
  constructor <;> nlinarith only [ht,J0_bounds.2,sq_nonneg (ang.B₁ t)]
theorem J_size (t : ℝ) : |ang.J t| ≤ 1 := by rw [ang_J,abs_of_pos J0_pos]; linarith only [J0_bounds.2]
theorem L_size (t : ℝ) : |ang.L t| ≤ 1 := by
  have hv := (div_lt_iff₀ (ang_good.pos t)).mp (ang_good.C_bounds t).2
  rw [ang_J] at hv
  rw [abs_of_pos (ang_good.L_pos t)]
  linarith only [hv,J0_bounds.2]
theorem J_der (t : ℝ) : deriv ang.J t = 0 := by
  rw [show ang.J=(fun _ => J0) from funext ang_J,deriv_const]
theorem L_der (t : ℝ) : deriv ang.L t = 2*(q-p)*ang.B₁ t*ang.B₂ t := by
  have h := ((((ang_B₁ t).pow 2).const_mul p).add (((ang_B₂ t).pow 2).const_mul q)).deriv
  change deriv ang.L t = _ at h
  rw [h]
  ring
theorem Ld_size (t : ℝ) : |deriv ang.L t| ≤ 10^20 := by
  rw [L_der]
  have hb : |2*(q-p)| ≤ 40 := by
    rw [abs_le];constructor <;> linarith only [p_bounds.1,p_bounds.2,q_bounds.1,q_bounds.2]
  exact (Full77.ArcSize.prod (Full77.ArcSize.prod hb (B₁_size t)) (B₂_size t)).trans (by norm_num)
theorem det_size (t : ℝ) : |ang.det t| ≤ 1 := by
  have he : ang.det t = ang.J t := by
    rw [Rays.det,(ang_B₁ t).deriv,(ang_B₂ t).deriv,Rays.J]
    ring
  rw [he]
  exact J_size t

namespace Safe
variable {h : ℝ} (hh : Safe h) (t : ℝ)
include hh

theorem den : 1 ≤ ang.den t h := by
  have hl := mul_pos (ang_good.L_pos t) (ang_good.Q_pos t hh.band_mem)
  have hp := mul_le_mul Chart.m_bounds.1.le J0_bounds.1.le (by norm_num) Chart.m_pos.le
  have hm := mul_le_mul hp (ang_good.QK_bounds t hh.band_mem).2.2.1.le
    (by norm_num) (mul_pos Chart.m_pos J0_pos).le
  rw [Rays.den,ang_J]
  linarith only [hl,hm]

theorem qlo : 1/G ≤ Q t h := by linarith only [smallG,(ang_good.QK_bounds t hh.band_mem).1]
theorem klo : 1/G ≤ K t h := by linarith only [smallG,(ang_good.QK_bounds t hh.band_mem).2.2.1]
theorem dlo : 1/G ≤ 2*ang.den t h := by linarith only [smallG,hh.den t]
theorem llo : 1/G ≤ Aux.L (y t h) := hh.left.trans (ang_good.clear t hh.mem)
theorem ablo : 1/G ≤ ang.ab t h := by
  have hm := ang_good.QK_bounds t hh.band_mem
  have ha := mul_le_mul hm.1.le hm.2.2.1.le (by norm_num) (ang_good.Q_pos t hh.band_mem).le
  unfold Rays.ab
  linarith only [ha,smallG]
theorem adlo : 1/G ≤ 2*ang.ab t h*ang.den t h := by
  have hp : 0 < ang.ab t h := (one_div_pos.mpr G_pos).trans_le (hh.ablo t)
  linarith only [mul_le_mul_of_nonneg_left (hh.den t) hp.le,hh.ablo t,hp]

theorem vertical : Fit 0 (eps*d2 ang.lam t h) 0 := by
  apply Fit.from_zero
  have hp := (scale_pos 701).trans_le (hh.bounds t).1
  have hd : 0 < 2*ang.lam t h*ang.den t h :=
    mul_pos (mul_pos (by norm_num) hp) (ang_good.den_pos t hh.band_mem)
  rw [abs_mul,abs_of_pos eps_pos,abs_of_neg (ang_good.lam_2_neg t hh.band_mem),
    ang_good.lam_2 t hh.band_mem,neg_mul,neg_mul,neg_div,neg_neg,mul_div_assoc',div_le_iff₀ hd]
  have hs := ang_good.QK_bounds t hh.band_mem
  have qa : ang.Q t h*ang.K t h ≤ 1 :=
    mul_le_one₀ hs.2.1 (ang_good.K_pos t hh.band_mem).le hs.2.2.2
  have hg : Chart.m ≤ G := by linarith only [Chart.m_bounds.2,G_huge]
  have hq : Chart.m*ang.Q t h*ang.K t h ≤ G := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right Chart.m_pos.le qa).trans hg
  have hr : scale 701 ≤ 2*ang.lam t h*ang.den t h := by
    linarith only [(hh.bounds t).1,hp,mul_le_mul_of_nonneg_left (hh.den t) hp.le]
  calc
    _ ≤ eps*G := mul_le_mul_of_nonneg_left hq eps_pos.le
    _ ≤ scale 2401 := by simpa only [pow_one,mul_comm] using shrink_eps (m:=1) (n:=2401) (by decide)
    _ = gap*scale 701 := (scale_prod 1700 701).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hr gap_pos.le
end Safe

namespace Coeff
theorem m : Fit 1 Chart.m Chart.m := Fit.same (Full77.ArcSize.m_size.trans (by norm_num))
theorem d : Fit 1 Whole77.d Whole77.d := Fit.same (by
  rw [abs_le];constructor <;> linarith only [d_bounds.1,d_bounds.2])
theorem p : Fit 1 (Data.p:ℝ) (Data.p:ℝ) := Fit.same (by
  have h : |Data.p| ≤ (10:ℚ)^20 := Data.p_size.trans (by norm_num)
  exact_mod_cast h)
theorem q : Fit 1 (Data.q:ℝ) (Data.q:ℝ) := Fit.same (by
  have h : |Data.q| ≤ (10:ℚ)^20 := Data.q_size.trans (by norm_num)
  exact_mod_cast h)
theorem c : Fit 1 (Data.c:ℝ) (Data.c:ℝ) := Fit.same (by
  have h : |Data.c| ≤ (10:ℚ)^20 := Data.c_size.trans (by norm_num)
  exact_mod_cast h)
theorem e : Fit 1 (Data.e:ℝ) (Data.e:ℝ) := Fit.same (by
  have h : |Data.e| ≤ (10:ℚ)^20 := Data.e_size.trans (by norm_num)
  exact_mod_cast h)
theorem gamma : Fit 1 (Data.gamma:ℝ) (Data.gamma:ℝ) := Fit.same (by
  have h : |Data.gamma| ≤ (10:ℚ)^20 := Data.gamma_size.trans (by norm_num)
  exact_mod_cast h)
theorem a0 : Fit 1 (Data.a0:ℝ) (Data.a0:ℝ) := Fit.same (by
  have h : |Data.a0| ≤ (10:ℚ)^20 := Data.a0_size.trans (by norm_num)
  exact_mod_cast h)
theorem a1 : Fit 1 (Data.a1:ℝ) (Data.a1:ℝ) := Fit.same (by
  have h : |Data.a1| ≤ (10:ℚ)^20 := Data.a1_size.trans (by norm_num)
  exact_mod_cast h)
theorem a2 : Fit 1 (Data.a2:ℝ) (Data.a2:ℝ) := Fit.same (by
  have h : |Data.a2| ≤ (10:ℚ)^20 := Data.a2_size.trans (by norm_num)
  exact_mod_cast h)
theorem a3 : Fit 1 (Data.a3:ℝ) (Data.a3:ℝ) := Fit.same (by
  have h : |Data.a3| ≤ (10:ℚ)^20 := Data.a3_size.trans (by norm_num)
  exact_mod_cast h)
theorem a4 : Fit 1 (Data.a4:ℝ) (Data.a4:ℝ) := Fit.same (by
  have h : |Data.a4| ≤ (10:ℚ)^20 := Data.a4_size.trans (by norm_num)
  exact_mod_cast h)
theorem a5 : Fit 1 (Data.a5:ℝ) (Data.a5:ℝ) := Fit.same (by
  have h : |Data.a5| ≤ (10:ℚ)^20 := Data.a5_size.trans (by norm_num)
  exact_mod_cast h)
theorem t0 : Fit 1 (Data.t0:ℝ) (Data.t0:ℝ) := Fit.same (by
  have h : |Data.t0| ≤ (10:ℚ)^20 := Data.t0_size.trans (by norm_num)
  exact_mod_cast h)
theorem t1 : Fit 1 (Data.t1:ℝ) (Data.t1:ℝ) := Fit.same (by
  have h : |Data.t1| ≤ (10:ℚ)^20 := Data.t1_size.trans (by norm_num)
  exact_mod_cast h)
theorem t3 : Fit 1 (Data.t3:ℝ) (Data.t3:ℝ) := Fit.same (by
  have h : |Data.t3| ≤ (10:ℚ)^20 := Data.t3_size.trans (by norm_num)
  exact_mod_cast h)
theorem t5 : Fit 1 (Data.t5:ℝ) (Data.t5:ℝ) := Fit.same (by
  have h : |Data.t5| ≤ (10:ℚ)^20 := Data.t5_size.trans (by norm_num)
  exact_mod_cast h)
theorem g : Fit 1 (Data.g:ℝ) (Data.g:ℝ) := Fit.same (by
  have h : |Data.g| ≤ (10:ℚ)^20 := Data.g_size.trans (by norm_num)
  exact_mod_cast h)
theorem uU : Fit 1 (Data.uU:ℝ) (Data.uU:ℝ) := Fit.same (by
  have h : |Data.uU| ≤ (10:ℚ)^20 := Data.uU_size.trans (by norm_num)
  exact_mod_cast h)
theorem uW : Fit 1 (Data.uW:ℝ) (Data.uW:ℝ) := Fit.same (by
  have h : |Data.uW| ≤ (10:ℚ)^20 := Data.uW_size.trans (by norm_num)
  exact_mod_cast h)
theorem r0 : Fit 1 (Data.r0:ℝ) (Data.r0:ℝ) :=
  Fit.same (Full77.CertReal.corr_abs.1.trans (by norm_num))
theorem r1 : Fit 1 (Data.r1:ℝ) (Data.r1:ℝ) :=
  Fit.same (Full77.CertReal.corr_abs.2.1.trans (by norm_num))
theorem r2 : Fit 1 (Data.r2:ℝ) (Data.r2:ℝ) :=
  Fit.same (Full77.CertReal.corr_abs.2.2.1.trans (by norm_num))
theorem s0 : Fit 1 (Data.s0:ℝ) (Data.s0:ℝ) :=
  Fit.same (Full77.CertReal.corr_abs.2.2.2.1.trans (by norm_num))
theorem s1 : Fit 1 (Data.s1:ℝ) (Data.s1:ℝ) :=
  Fit.same (Full77.CertReal.corr_abs.2.2.2.2.1.trans (by norm_num))
theorem s2 : Fit 1 (Data.s2:ℝ) (Data.s2:ℝ) :=
  Fit.same (Full77.CertReal.corr_abs.2.2.2.2.2.trans (by norm_num))
end Coeff

namespace Adjacent
variable {h k : ℝ} (H : Adjacent h k) (t : ℝ)
include H

theorem u : Fit 2 (U t h) (U t k) := (H.lam t).mul (Fit.unit (B₁_size t))
theorem w : Fit 2 (W t h) (W t k) := (H.lam t).mul (Fit.unit (B₂_size t))
theorem xx : Fit 5 (x t h) (x t k) := (Coeff.c.mul (H.u t)).add (Coeff.e.mul (H.w t))
theorem yy : Fit 5 (y t h) (y t k) := (Coeff.e.neg.mul (H.u t)).add (Coeff.c.mul (H.w t))
theorem qq : Fit 5 (ang.Q t h) (ang.Q t k) := by
  rw [Rays.Q_eq,Rays.Q_eq]
  exact Fit.one.sub ((Fit.unit (J_size t)).mul (H.lam t).sq)
theorem kk : Fit 5 (ang.K t h) (ang.K t k) := by
  rw [Rays.K_eq,Rays.K_eq]
  exact Fit.one.sub ((Fit.unit (L_size t)).mul (H.lam t).sq)
theorem ab : Fit 11 (ang.ab t h) (ang.ab t k) := (H.qq t).mul (H.kk t)
theorem den : Fit 9 (ang.den t h) (ang.den t k) :=
  ((Coeff.m.mul (Fit.unit (J_size t))).mul (H.kk t)).add ((Fit.unit (L_size t)).mul (H.qq t))
theorem angular : Fit 24 (d1 ang.lam t h) (d1 ang.lam t k) := by
  rw [ang_good.lam_1 t H.first.band_mem,ang_good.lam_1 t H.second.band_mem,J_der]
  simp only [zero_mul,zero_add]
  exact ((H.lam t).neg.mul ((Fit.same (Ld_size t)).mul (H.qq t))).div
    (Fit.two.mul (H.den t)) (H.first.dlo t) (H.second.dlo t)

end Adjacent

end
end Whole77
