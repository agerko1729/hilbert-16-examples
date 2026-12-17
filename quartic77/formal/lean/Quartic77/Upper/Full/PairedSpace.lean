import Quartic77.Upper.Full.PairedRadius

/-! Coefficient and curvature bounds at neighboring levels. -/
namespace Whole77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

theorem Fit.suppress {n : ℕ} {a b : ℝ} (h : Fit n a b) (hn : n ≤ 800) :
    Fit 0 (step true*a) (step false*b) := by
  change Fit 0 (eps*a) (0*b)
  rw [zero_mul]
  apply Fit.from_zero
  rw [abs_mul,abs_of_pos eps_pos,mul_comm]
  exact (mul_le_mul_of_nonneg_right h.bd.left eps_pos.le).trans (shrink_eps (n:=1700) (by omega))

namespace Adjacent
variable {h k : ℝ} (H : Adjacent h k) (t : ℝ)
include H

theorem wall : Fit 6 (Aux.L (y t h)) (Aux.L (y t k)) := (H.yy t).add Coeff.d
theorem ev : Fit 12 (ang.ev t h) (ang.ev t k) :=
  (Coeff.g.neg.mul Coeff.m).div (H.qq t) (H.first.qlo t) (H.second.qlo t)
theorem shift : Fit 14 (ang.shift t h) (ang.shift t k) :=
  ((Coeff.uU.mul (H.u t)).add (Coeff.uW.mul (H.w t))).div (H.kk t) (H.first.klo t) (H.second.klo t)
theorem factor_fit : Fit 1 (factor true t h) (factor false t k) :=
  Fit.one.add ((H.shift t).suppress (by decide))
theorem factor_lo : 1/G ≤ factor true t h := by
  have hf := H.factor_fit t
  rw [show factor false t k=1 by simp [factor,step]] at hf
  exact hf.positive (by decide)

theorem rate : Fit 5 ((Data.a2:ℝ)*W t h-(Data.a5:ℝ)*U t h)
    ((Data.a2:ℝ)*W t k-(Data.a5:ℝ)*U t k) := (Coeff.a2.mul (H.w t)).sub (Coeff.a5.mul (H.u t))

theorem oU : Fit 15 (ou (U t h) (W t h)) (ou (U t k) (W t k)) :=
  (((H.qq t).mul (H.rate t)).mul (H.u t)).sub
    ((Coeff.a3.add (Coeff.a4.mul (H.qq t))).add (Coeff.a5.mul (H.qq t).sq))
theorem oW : Fit 15 (ow (U t h) (W t h)) (ow (U t k) (W t k)) :=
  (((H.qq t).mul (H.rate t)).mul (H.w t)).add
    ((Coeff.a0.add (Coeff.a1.mul (H.qq t))).add (Coeff.a2.mul (H.qq t).sq))
theorem rotcurl : Fit 32 (curl (U t h) (W t h)) (curl (U t k) (W t k)) := by
  have ha := ((Fit.two.mul (H.u t)).mul ((H.kk t).add (Coeff.p.mul (H.qq t)))).mul (H.oW t)
  have hb := ((Fit.two.mul (H.w t)).mul ((H.kk t).add (Coeff.q.mul (H.qq t)))).mul (H.oU t)
  have hc := (H.u t).mul ((Fit.two.mul Coeff.a1).add ((Fit.five.mul Coeff.a2).mul (H.qq t)))
  have hd := (H.w t).mul ((Fit.two.mul Coeff.a4).add ((Fit.five.mul Coeff.a5).mul (H.qq t)))
  exact ((ha.sub hb).sub ((H.ab t).mul (hc.add hd))).mono (by decide)
theorem cur : Fit 62 (ang.cur t h) (ang.cur t k) :=
  ((Coeff.m.mul (Fit.unit (det_size t))).mul (H.rotcurl t)).div
    ((Fit.two.mul (H.ab t)).mul (H.den t)) (H.first.adlo t) (H.second.adlo t)

theorem wallT : Fit 32 (Aux.T (x t h)) (Aux.T (x t k)) := by
  have hx := H.xx t
  have hc : Fit 17 (x t h^3) (x t k^3) := by
    rw [pow_succ (x t h) 2,pow_succ (x t k) 2]
    exact hx.sq.mul hx
  have hf : Fit 29 (x t h^5) (x t k^5) := by
    rw [show (5:ℕ)=3+2 by decide,pow_add,pow_add]
    exact hc.mul hx.sq
  exact ((Coeff.t0.add (Coeff.t1.mul hx)).add (Coeff.t3.mul hc)).add (Coeff.t5.mul hf)
theorem wallb : Fit 25 (Aux.b (x t h)) (Aux.b (x t k)) := by
  have hx : Fit 23 (x t h^4) (x t k^4) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul]
    exact (H.xx t).sq.sq
  exact Coeff.t5.neg.mul hx
end Adjacent

theorem factor_false_lo (t h : ℝ) : 1/G ≤ factor false t h := by
  rw [show factor false t h=1 by simp [factor,step]]
  linarith only [smallG]

private theorem prim_estimate {f : ℝ→ℝ} {B : ℝ} (hf : ∀ t, |f t| ≤ B) (t : ℝ) :
    |-(∫ z in t..t+Real.pi, f z)/2| ≤ 2*B := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=t) (b:=t+Real.pi) (f:=f) (C:=B) (fun z _ => (Real.norm_eq_abs _).le.trans (hf z))
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos Real.pi_pos] at he
  have hb := (abs_nonneg (f t)).trans (hf t)
  have hr := mul_le_mul_of_nonneg_left Real.pi_lt_four.le hb
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [he,hr]

theorem Adjacent.odd_fit {h k : ℝ} (H : Adjacent h k) (t : ℝ) : Fit 63 (odd t h) (odd t k) := by
  have hv := G_step (show (2:ℝ) ≤ G by linarith only [G_ten]) 62
  refine ⟨⟨(prim_estimate (fun z => (H.cur z).bd.left) t).trans hv,
    (prim_estimate (fun z => (H.cur z).bd.right) t).trans hv,?_⟩⟩
  have ha := prim_estimate (fun z => (H.cur z).bd.close) t
  rw [intervalIntegral.integral_sub ((cur_one.cont H.first.mem).intervalIntegrable _ _)
    ((cur_one.cont H.second.mem).intervalIntegrable _ _),neg_sub,sub_div,←mul_assoc] at ha
  have he : -(∫ z in t..t+Real.pi, ang.cur z h)/2-(-(∫ z in t..t+Real.pi, ang.cur z k)/2) =
    (∫ z in t..t+Real.pi, ang.cur z k)/2-(∫ z in t..t+Real.pi, ang.cur z h)/2 := by ring
  unfold odd prim
  rw [he]
  exact ha.trans (mul_le_mul_of_nonneg_right hv gap_pos.le)

theorem Adjacent.gauge_fit {h k : ℝ} (H : Adjacent h k) (t : ℝ) : Fit 64 (gauge t h) (gauge t k) :=
  (H.odd_fit t).add (H.ev t)
end
end Whole77
