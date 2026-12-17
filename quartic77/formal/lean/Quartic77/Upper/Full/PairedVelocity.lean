import Quartic77.Upper.Full.PairedSpace

/-! The transverse column only enters the displacement multiplied by
the small perturbation. Its velocity is estimated after this multiplication. -/
namespace Whole77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

def weight (i b : Bool) := if i then step b else 1

namespace Adjacent
variable {h k : ℝ} (H : Adjacent h k) (t : ℝ) (i : Bool)
include H

theorem du : Fit 26 (weight i true*ang.du i t h) (weight i false*ang.du i t k) := by
  cases i
  · change Fit 26 (1*d1 ang.U t h) (1*d1 ang.U t k)
    rw [one_mul,one_mul,ang_good.U_1 t H.first.band_mem,ang_good.U_1 t H.second.band_mem,(ang_B₁ t).deriv]
    exact ((H.angular t).mul (Fit.unit (B₁_size t))).add ((H.lam t).mul (Fit.unit (B₂_size t)).neg)
  · change Fit 26 (eps*d2 ang.U t h) (0*d2 ang.U t k)
    rw [zero_mul,ang_good.U_2 t H.first.band_mem,←mul_assoc]
    have hv := (H.first.vertical t).mul (Fit.unit (B₁_size t))
    rw [zero_mul] at hv
    exact hv.mono (by decide)
theorem dw : Fit 26 (weight i true*ang.dw i t h) (weight i false*ang.dw i t k) := by
  cases i
  · change Fit 26 (1*d1 ang.W t h) (1*d1 ang.W t k)
    rw [one_mul,one_mul,ang_good.W_1 t H.first.band_mem,ang_good.W_1 t H.second.band_mem,(ang_B₂ t).deriv]
    exact ((H.angular t).mul (Fit.unit (B₂_size t))).add ((H.lam t).mul (Fit.unit (B₁_size t)))
  · change Fit 26 (eps*d2 ang.W t h) (0*d2 ang.W t k)
    rw [zero_mul,ang_good.W_2 t H.first.band_mem,←mul_assoc]
    have hv := (H.first.vertical t).mul (Fit.unit (B₂_size t))
    rw [zero_mul] at hv
    exact hv.mono (by decide)
theorem dx : Fit 29 (weight i true*ang.dx i t h) (weight i false*ang.dx i t k) := by
  have he (s z : ℝ) : s*ang.dx i t z=c*(s*ang.du i t z)+e*(s*ang.dw i t z) := by unfold Rays.dx;ring
  rw [he,he]
  exact (Coeff.c.mul (H.du t i)).add (Coeff.e.mul (H.dw t i))
theorem dy : Fit 29 (weight i true*ang.dy i t h) (weight i false*ang.dy i t k) := by
  have he (s z : ℝ) : s*ang.dy i t z= -e*(s*ang.du i t z)+c*(s*ang.dw i t z) := by unfold Rays.dy;ring
  rw [he,he]
  exact (Coeff.e.neg.mul (H.du t i)).add (Coeff.c.mul (H.dw t i))
theorem dk : Fit 34 (weight i true*ang.dk i t h) (weight i false*ang.dk i t k) := by
  have he (s z : ℝ) : s*ang.dk i t z= -2*(p*U t z*(s*ang.du i t z)+q*W t z*(s*ang.dw i t z)) := by
    unfold Rays.dk Aux.dK p q U W;ring
  rw [he,he]
  exact Fit.two.neg.mul (((Coeff.p.mul (H.u t)).mul (H.du t i)).add ((Coeff.q.mul (H.w t)).mul (H.dw t i)))
theorem ds : Fit 59 (weight i true*ang.ds i t h) (weight i false*ang.ds i t k) := by
  have he (s z : ℝ) : s*ang.ds i t z=(Aux.shift (s*ang.du i t z) (s*ang.dw i t z)-
    ang.shift t z*(s*ang.dk i t z))/ang.K t z := by unfold Rays.ds Aux.shift;ring
  rw [he,he]
  exact (((Coeff.uU.mul (H.du t i)).add (Coeff.uW.mul (H.dw t i))).sub ((H.shift t).mul (H.dk t i))).div
    (H.kk t) (H.first.klo t) (H.second.klo t)
theorem ell : Fit 39 (weight i true*ang.ell i t h) (weight i false*ang.ell i t k) := by
  unfold Rays.ell
  rw [←mul_div_assoc,←mul_div_assoc]
  exact (H.dy t i).div (H.wall t) (H.first.llo t) (H.second.llo t)
theorem corr : Fit 55 (weight i true*ang.corr i t h) (weight i false*ang.corr i t k) := by
  have he (s z : ℝ) : s*ang.corr i t z=Aux.correction (ang.U t z) (ang.W t z)
    (s*ang.du i t z) (s*ang.dw i t z)/ang.ab t z := by unfold Rays.corr Aux.correction;ring
  rw [he,he]
  have ha := (Coeff.r0.add (Coeff.r1.mul (H.qq t))).add (Coeff.r2.mul (H.kk t))
  have hb := (Coeff.s0.add (Coeff.s1.mul (H.qq t))).add (Coeff.s2.mul (H.kk t))
  exact ((((H.w t).mul ha).mul (H.du t i)).add (((H.u t).mul hb).mul (H.dw t i))).div
    (H.ab t) (H.first.ablo t) (H.second.ablo t)
theorem normal : Fit 58 (weight i true*ang.n i t h) (weight i false*ang.n i t k) := by
  have he (s z : ℝ) : s*ang.n i t z=(ou (ang.U t z) (ang.W t z)*(s*ang.du i t z)+
    ow (ang.U t z) (ang.W t z)*(s*ang.dw i t z))/ang.ab t z := by unfold Rays.n;ring
  rw [he,he]
  exact (((H.oU t).mul (H.du t i)).add ((H.oW t).mul (H.dw t i))).div
    (H.ab t) (H.first.ablo t) (H.second.ablo t)
theorem mu : Fit 59 (weight i true*ang.mu i t h) (weight i false*ang.mu i t k) := by
  have he (s z : ℝ) : s*ang.mu i t z=s*ang.n i t z-(Data.g:ℝ)*(s*ang.dk i t z)/ang.ab t z := by unfold Rays.mu;ring
  rw [he,he]
  exact (H.normal t i).sub ((Coeff.g.mul (H.dk t i)).div (H.ab t) (H.first.ablo t) (H.second.ablo t))

theorem motion : Fit 67 (weight i true*move i true t h) (weight i false*move i false t k) := by
  have he (s z : ℝ) (b : Bool) : s*move i b t z=s*ang.ell i t z+(s*ang.ds i t z)/(Chart.m*factor b t z) := by
    unfold move;ring
  rw [he,he]
  have hd (b : Bool) (z : ℝ) (hh : 1/G ≤ factor b t z) : 1/G ≤ Chart.m*factor b t z :=
    hh.trans (le_mul_of_one_le_left ((one_div_pos.mpr G_pos).le.trans hh) (by linarith only [Chart.m_bounds.1]))
  exact (H.ell t i).add ((H.ds t i).div (Coeff.m.mul (H.factor_fit t)) (hd _ _ (H.factor_lo t))
    (hd _ _ (factor_false_lo t k)))

theorem extra_fit : Fit 95 (weight i true*extra i true t h) (weight i false*extra i false t k) := by
  have he (s z : ℝ) (b : Bool) : s*extra i b t z=(s*ang.corr i t z+(Aux.b (x t z)*(s*ang.dx i t z)+
    Aux.T (x t z)*(s*ang.ell i t z))/ang.ab t z-ang.shift t z*(s*ang.mu i t z))/factor b t z := by
    unfold extra;ring
  rw [he,he]
  have hv := (((H.wallb t).mul (H.dx t i)).add ((H.wallT t).mul (H.ell t i))).div
    (H.ab t) (H.first.ablo t) (H.second.ablo t)
  exact (((H.corr t i).add hv).sub ((H.shift t).mul (H.mu t i))).div
    (H.factor_fit t) (H.factor_lo t) (factor_false_lo t k)

theorem drive_fit : Fit 68 (weight i true*drive i true t h) (weight i false*drive i false t k) := by
  have he (s z : ℝ) (b : Bool) : s*drive i b t z=gamma*(s*ang.mu i t z+step b*(s*extra i b t z))-s*move i b t z := by
    unfold drive;ring
  rw [he,he]
  exact (Coeff.gamma.mul ((H.mu t i).add ((H.extra_fit t i).suppress (by decide)))).sub (H.motion t i)

theorem denom_fit : Fit 69 (denom true t h) (denom false t k) :=
  Fit.one.sub (H.drive_fit t true)
theorem denom_lo : 1/G ≤ denom true t h := by
  have hf := H.denom_fit t
  rw [show denom false t k=1 by simp [denom,step]] at hf
  exact hf.positive (by decide)

theorem stable : |F true t h-F false t k| ≤ scale 1420 := by
  have hv := H.drive_fit t false
  have he := H.extra_fit t false
  change Fit 68 (1*drive false true t h) (1*drive false false t k) at hv
  change Fit 95 (1*extra false true t h) (1*extra false false t k) at he
  rw [one_mul,one_mul] at he hv
  have hw : 1/G ≤ denom false t k := by simp only [denom,step,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero];linarith only [smallG]
  have hd : Fit 141 (D true t h) (D false t k) := hv.div (H.denom_fit t) (H.denom_lo t) hw
  have hp : Fit 239 (F true t h) (F false t k) := he.add (((H.gauge_fit t).add (H.extra_fit t true)).mul hd)
  exact hp.close (by decide)

end Adjacent
end
end Whole77
