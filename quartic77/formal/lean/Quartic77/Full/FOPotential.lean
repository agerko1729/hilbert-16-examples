import Quartic77.Full.FOHalf
import Quartic77.Full.FOAlphaBase

/-! # A periodic primitive and the exact return coordinate -/
namespace Full77
noncomputable section
open Quartic77.Fixed Function MeasureTheory
set_option autoImplicit false
local notation "π" => Real.pi
variable (t : ℝ) {h : ℝ} (hh : h ∈ strip)
include hh

private theorem odd_vert :
    d2 (prim (ang.n false)) t h = ang.n true t h-odd t h := by
  have hc : Continuous (fun t => d2 (ang.n false) t h) :=
    continuous_iff_continuousAt.mpr (fun s =>
      ((n_one false).vert s hh).comp (f:=fun u : ℝ => (u,h)) (x:=s) (continuousAt_id.prodMk continuousAt_const))
  have he (s : ℝ) : HasDerivAt (fun u => ang.n true u h)
      (d2 (ang.n false) s h+ang.cur s h) s := by
    apply (d1_has (n_one true s h hh).differentiableAt_one).congr_deriv
    linarith only [ang_good.exterior s (strip_band hh)]
  have h1 := hc.intervalIntegrable (μ:=volume) t (t+π)
  have h2 := (cur_one.cont hh).intervalIntegrable (μ:=volume) t (t+π)
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2,Half.n t hh] at ha
  rw [prim_d2 (n_one false) t hh]
  unfold odd prim
  linarith only [ha]

theorem I_one : ContDiffAt ℝ 1 (uncurry I) (t,h) :=
  (prim_smooth (n_one false) t hh).add (ang_good.ev_one t (strip_band hh))

theorem I_has (i : Bool) : HasDerivAt (row i t h I)
    (ang.mu i t h-gauge t h*tag i) (atV i t h) := by
  have hd : HasDerivAt (row i t h (prim (ang.n false)))
      (ang.n i t h-odd t h*tag i) (atV i t h) := by
    cases i
    · rw [show tag false = 0 from rfl,mul_zero,sub_zero]
      exact prim_der (n_one false) t hh (Half.n t hh false)
    · rw [show tag true = 1 from rfl,mul_one,←odd_vert t hh]
      exact d2_has (prim_smooth (n_one false) t hh).differentiableAt_one
  apply (hd.add (ang_good.ev_has t (strip_band hh) i)).congr_deriv
  unfold gauge
  ring

theorem E_period : E (t+2*π) h = E t h := by
  have ho := prim_half (fun s => Half.n s hh false)
  rw [show t+2*π = (t+π)+π by ring]
  simp only [E,I,Full77.y,Half.y,Half.shift,Half.ev,ho,neg_neg]

theorem E_one (hf : factor true t h ≠ 0) : ContDiffAt ℝ 1 (uncurry E) (t,h) := by
  have hL : Aux.L (y t h) ≠ 0 := (lt_of_lt_of_le (lt_trans (by norm_num) hh.1)
    (ang_good.clear t hh)).ne'
  have ha : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => 1+eps*ang.shift p.1 p.2) (t,h) :=
    contDiffAt_const.add (contDiffAt_const.mul (ang_good.shift_one t (strip_band hh)))
  have hb : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => Aux.L (y p.1 p.2)) (t,h) :=
    ((ang_good.y_smooth t (strip_band hh)).of_le (by norm_num)).add contDiffAt_const
  exact ((contDiffAt_snd.add ((ha.log hf).div_const _)).add (contDiffAt_const.mul (hb.log hL))).sub
    (contDiffAt_const.mul (I_one t hh))

theorem E_part (hf : factor true t h ≠ 0) (i : Bool) :
    part i E t h = tag i+eps*move i true t h-sigma*(ang.mu i t h-gauge t h*tag i) := by
  have hb := strip_band hh
  have ht : HasDerivAt (fun s => (cut i t h s).2) (tag i) (atV i t h) := by
    cases i
    · exact hasDerivAt_const t h
    · exact hasDerivAt_id' h
  have ha := (((ang_good.shift_has t hb i).const_mul eps).const_add 1).log
    (by rw [row_self]; exact hf)
  have hc := ((ang_good.dy_has t hb i).add_const d).log
    (by rw [row_self]; exact (lt_of_lt_of_le (lt_trans (by norm_num) hh.1) (ang_good.clear t hh)).ne')
  apply via_row i
  apply (((ht.add (ha.div_const Chart.m)).add (hc.const_mul eps)).sub
    ((I_has t hh i).const_mul sigma)).congr_deriv
  simp only [row_self,move,factor,step,if_true,Rays.ell,Aux.L,d,div_eq_mul_inv,mul_inv_rev]
  ring

end
end Full77
