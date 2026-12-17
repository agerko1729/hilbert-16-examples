import Quartic77.Upper.Full.Regular
import Quartic77.Upper.Full.Clearance
import Quartic77.Full.FORealCorrect
import Quartic77.Full.FOPeriod

/-! The projective period formula holds arbitrarily close to tangency from the inside. -/
namespace Full77.Upper
noncomputable section
open Quartic77.Fixed Function MeasureTheory Set
set_option autoImplicit false

def intBand := { h : ℝ | 0 < h ∧ h ∈ band }

private theorem clear {h : ℝ} {r : Rays} (g : r.Regular) (t : ℝ) (hh : h ∈ intBand) :
    h ≤ d+r.y t h ∧ h ≤ d-r.y t h := by
  have hu := sides g t hh.2 hh.1
  constructor
  · nlinarith only [hu.1, sq_nonneg (r.x t h-xi),sq_nonneg (r.y t h+d)]
  · nlinarith only [hu.2, sq_nonneg (r.x t h+xi),sq_nonneg (r.y t h-d)]

theorem rat_clear {h : ℝ} (t : ℝ) (hh : h ∈ intBand) : h ≤ d+rat.y t h ∧ h ≤ d-rat.y t h := clear rat_good t hh
theorem ang_clear {h : ℝ} (t : ℝ) (hh : h ∈ intBand) : h ≤ d+ang.y t h ∧ h ≤ d-ang.y t h := clear ang_good t hh

private theorem cts {f : ℝ → ℝ → ℝ} {h : ℝ} (hf : ∀ t, ContDiffAt ℝ 1 (uncurry f) (t,h)) :
    Continuous (fun t => f t h) :=
  continuous_iff_continuousAt.mpr (fun t => (d1_has (hf t).differentiableAt_one).continuousAt)

section
variable {h : ℝ}
theorem pair_smooth {r : Rays} (G : r.Regular) (t : ℝ) (hh : h ∈ intBand)
    (hp : h ≤ d+r.y t h ∧ h ≤ d-r.y t h) {v : ℝ → ℝ → ℝ} (hv : ContDiffAt ℝ 1 (uncurry v) (t,h)) :
    ContDiffAt ℝ 1 (fun p : ℝ×ℝ => r.pair p.1 p.2 (v p.1 p.2)) (t,h) := by
  have hb := hh.2
  have hq := G.shift_one t hb
  have hn := G.n_one t hb false
  have ha := G.te_one t hb
  have ho := G.tor_one t hb
  have hy : ContDiffAt ℝ 1 (uncurry r.y) (t,h) := (G.y_smooth t hb).of_le (by norm_num)
  have hd := G.dy_one t hb false
  have hu : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => r.common p.1 p.2 (v p.1 p.2)) (t,h) :=
    contDiffAt_const.mul (((G.corr_one t hb false).add (((contDiffAt_const.mul hv).sub hq).mul hn)).add
      ((hq.mul (G.cur_one t hb)).div_const _))
  exact (hu.add ((((ha.add ho).sub hv).mul hd).div (contDiffAt_const.add hy) ((hh.1).trans_le hp.1).ne')).sub
    ((((ha.sub ho).add hv).mul hd).div (contDiffAt_const.sub hy) ((hh.1).trans_le hp.2).ne')

theorem density_smooth (t : ℝ) (hh : h ∈ intBand) : ContDiffAt ℝ 1 (uncurry density) (t,h) :=
  pair_smooth rat_good t hh (rat_clear t hh) (A_smooth t hh.2)

theorem density_cont (hh : h ∈ intBand) : Continuous (fun t => density t h) :=
  cts (fun t => density_smooth t hh)

theorem logTerm_smooth (t : ℝ) (hh : h ∈ intBand) : ContDiffAt ℝ 1 (uncurry logTerm) (t,h) := by
  have hp := rat_clear t hh
  have hy : ContDiffAt ℝ 1 (uncurry rat.y) (t,h) := (rat_good.y_smooth t (hh.2)).of_le (by norm_num)
  have hd := rat_good.dy_one t (hh.2) false
  exact (hd.div (contDiffAt_const.add hy) ((hh.1).trans_le hp.1).ne').sub
    (hd.div (contDiffAt_const.sub hy) ((hh.1).trans_le hp.2).ne')

theorem logTerm_cont (hh : h ∈ intBand) : Continuous (fun t => logTerm t h) :=
  cts (fun t => logTerm_smooth t hh)

theorem logTerm_eq (hh : h ∈ intBand) : (∫ t in (-1:ℝ)..1, logTerm t h) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.log (d+rat.y s h)+Real.log (d-rat.y s h))
      (logTerm t h) t := by
    have hy : HasDerivAt (fun s => rat.y s h) (rat.dy false t h) t := rat_good.dy_has t (hh.2) false
    have hp := rat_clear t hh
    apply (((hy.const_add d).log ((hh.1).trans_le hp.1).ne').add
      ((hy.const_sub d).log ((hh.1).trans_le hp.2).ne')).congr_deriv
    unfold logTerm
    ring
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((logTerm_cont hh).intervalIntegrable (-1) 1)
  rw [hv,rat_y_end,sub_neg_eq_add,←sub_eq_add_neg]
  ring

end
local notation "π" => Real.pi
local notation "m" => Chart.m
section
variable (t : ℝ) {h : ℝ} (hh : h ∈ intBand)
include hh

theorem paired_cont : Continuous (fun t => paired t h) :=
  cts (fun t => pair_smooth ang_good t hh (ang_clear t hh) (odd_smooth t hh.2))

theorem rate_der : HasDerivAt (fun s => compensator s h) (rate t h) t := by
  have hu : HasDerivAt (fun s => ang.ev s h) (ang.mu false t h-ang.n false t h) t := by
    have he := ang_good.ev_has t hh.2 false
    rw [show tag false = 0 from rfl,mul_zero,sub_zero] at he
    exact he
  have hs : HasDerivAt (fun s => ang.shift s h) (ang.ds false t h) t := ang_good.shift_has t hh.2 false
  apply (((hu.pow 2).const_mul gamma).sub ((((odd_der t hh.2).const_mul 2).mul hs).div_const m)).congr_deriv
  unfold rate
  ring

theorem compensator_half : compensator (t+π) h = compensator t h := by
  simp only [compensator,Half.ev,Half.odd t hh.2,Half.shift]
  ring

omit hh in
private theorem form_nominal :
    F false t h = ang.corr false t h +
    (Aux.b (x t h)*ang.dx false t h + Aux.T (x t h)*ang.ell false t h)/ang.ab t h -
    ang.shift t h*ang.mu false t h +
    (odd t h+ang.ev t h)*(gamma*ang.mu false t h-ang.ell false t h-ang.ds false t h/m) := by
  simp only [F,D,denom,drive,move,extra,factor,gauge,step,Bool.false_eq_true,if_false,
    zero_mul,sub_zero,add_zero,mul_one,div_one]
  ring

theorem pair_id : F false t h + F false (t+π) h = paired t h+rate t h := by
  have ht (z : ℝ) : Aux.T (-z) = 2*(Data.t0:ℝ)-Aux.T z := by unfold Aux.T; ring
  have hb (z : ℝ) : Aux.b (-z) = Aux.b z := by unfold Aux.b; ring
  have hv : ang.ell false (t+π) h = -ang.dy false t h/(d-ang.y t h) := by
    rw [Rays.ell,Half.dy t hh.2,Half.y]
    congr 1
    unfold Aux.L d
    ring
  have hu : ang.ell false t h = ang.dy false t h/(d+ang.y t h) := by
    unfold Rays.ell Aux.L d
    rw [add_comm]
  simp only [form_nominal,paired,Rays.pair,Rays.te,Rays.tor,Rays.common,rate,x,
    Rays.mu,Half.dk t hh.2,Half.corr t hh.2,Half.dx t hh.2,Half.ds t hh.2,Half.n t hh.2,Half.odd t hh.2,
    Half.x,Half.ev,Half.ab,Half.shift,ht,hb,hv,hu]
  ring


theorem F_cont : Continuous (fun t => F false t h) := by
  simp_rw [form_nominal]
  have a : Continuous (fun t => ang.corr false t h) := cts fun t => ang_good.corr_one t hh.2 false
  have b : Continuous (fun t => x t h) := cts fun t => (ang_good.x_smooth t hh.2).of_le (by norm_num)
  have c₁ : Continuous (fun t => ang.du false t h) := cts fun t => ang_good.du_smooth t hh.2 false
  have c₂ : Continuous (fun t => ang.dw false t h) := cts fun t => ang_good.dw_smooth t hh.2 false
  have cx : Continuous (fun t => ang.dx false t h) := (continuous_const.mul c₁).add (continuous_const.mul c₂)
  have cw : Continuous (fun t => ang.dy false t h) := cts fun t => ang_good.dy_one t hh.2 false
  have cy : Continuous (fun t => ang.y t h) := cts fun t => (ang_good.y_smooth t hh.2).of_le (by norm_num)
  have cu : Continuous (fun t => ang.U t h) := cts fun t => ang_good.U_one t hh.2
  have cv : Continuous (fun t => ang.W t h) := cts fun t => ang_good.W_one t hh.2
  have dk : Continuous (fun t => ang.dk false t h) := by unfold Rays.dk Aux.dK; fun_prop
  have el : Continuous (fun t => ang.ell false t h) :=
    cw.div (cy.add continuous_const) (fun t => by
      change ang.y t h+d ≠ 0
      rw [add_comm]
      exact (hh.1.trans_le (ang_clear t hh).1).ne')
  have ab : Continuous (fun t => ang.ab t h) := cts fun t => ang_good.ab_one t hh.2
  have sh : Continuous (fun t => ang.shift t h) := cts fun t => ang_good.shift_one t hh.2
  have ds : Continuous (fun t => ang.ds false t h) :=
    (((continuous_const.mul c₁).add (continuous_const.mul c₂)).sub (sh.mul dk)).div
      (cts fun t => ang_good.K_one t hh.2) (fun t => (ang_good.K_pos t hh.2).ne')
  have hN (t : ℝ) := (ang_good.ab_pos t hh.2).ne'
  have mu : Continuous (fun t => ang.mu false t h) :=
    ((n_one false).cont hh.2).sub ((continuous_const.mul dk).div ab hN)
  have od : Continuous (fun t => odd t h) := cts fun t => odd_smooth t hh.2
  have ev : Continuous (fun t => ang.ev t h) := cts fun t => ang_good.ev_one t hh.2
  have bb : Continuous Aux.b := by unfold Aux.b; fun_prop
  have bt : Continuous Aux.T := by unfold Aux.T; fun_prop
  exact ((a.add ((((bb.comp b).mul cx).add ((bt.comp b).mul el)).div ab hN)).sub (sh.mul mu)).add
    ((od.add ev).mul (((continuous_const.mul mu).sub el).sub (ds.div_const _)))

end

variable {h : ℝ} (hh : h ∈ intBand)
include hh

theorem half_integral : (∫ t in (0:ℝ)..2*π, F false t h) = ∫ t in (0:ℝ)..π, paired t h := by
  have hc := F_cont hh
  have hs : Continuous (fun t => F false (t+π) h) := hc.comp (continuous_id.add continuous_const)
  have hp := paired_cont hh
  have he (t : ℝ) : rate t h = F false t h+F false (t+π) h-paired t h := by
    linarith only [pair_id t hh]
  have hr : Continuous (fun t => rate t h) := by
    simp_rw [he]
    exact (hc.add hs).sub hp
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => rate_der t hh)
    (hr.intervalIntegrable (μ:=volume) 0 π)
  have hz : compensator π h = compensator 0 h := by simpa only [zero_add] using compensator_half 0 hh
  rw [hz,sub_self] at hv
  have he' : (∫ t in (0:ℝ)..π, F false t h+F false (t+π) h) = ∫ t in (0:ℝ)..π, paired t h+rate t h :=
    intervalIntegral.integral_congr (fun t _ => pair_id t hh)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hr.intervalIntegrable _ _),hv,add_zero,
    intervalIntegral.integral_comp_add_right (fun t => F false t h) π,zero_add,←two_mul,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at he'
  exact he'

theorem period_eq : (∫ t in (0:ℝ)..2*π, F false t h) = period h := by
  rw [half_integral hh,period]
  have hc : ContinuousOn (fun t : ℝ => 2/(1+t^2)) (uIcc (-1:ℝ) 1) := by
    exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => (show 0 < (1:ℝ)+t^2 by positivity).ne')).continuousOn
  have he := intervalIntegral.integral_comp_mul_deriv' (fun s _ => phase_der s) hc
    (paired_cont hh).continuousOn
  rw [phase_left,phase_right] at he
  rw [←he]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [comp_apply,←(phase_der t).deriv]
  exact Reparam.pair t hh.2 (odd (phase t) h)

theorem nominal_eq : Scalar.nominal F h = period h := period_eq hh

end
end Full77.Upper
