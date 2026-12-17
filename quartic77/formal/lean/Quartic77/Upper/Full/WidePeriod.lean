import Quartic77.Upper.Full.WideGauge

/-! # Transport of the odd primitive to the rational chart -/
namespace Whole77
noncomputable section
open Quartic77.Fixed Function
set_option autoImplicit false
local notation "π" => Real.pi
variable (t : ℝ) {h : ℝ} (hh : h ∈ strip)
include hh

theorem ang_clear : h ≤ d+ang.y t h ∧ h ≤ d-ang.y t h := by
  have h1 := ang_good.clear t hh
  have h2 := ang_good.clear (t+π) hh
  rw [Half.y] at h2
  change h ≤ ang.y t h+d at h1
  change h ≤ -ang.y t h+d at h2
  constructor <;> linarith only [h1,h2]

theorem rat_clear : h ≤ d+rat.y t h ∧ h ≤ d-rat.y t h := by
  rw [←y_phase]
  exact ang_clear (phase t) hh

omit hh in
theorem rat_y_end : rat.y 1 h = -rat.y (-1) h := by
  rw [←y_phase,←y_phase,phase_right,phase_left]
  simpa only [zero_add] using y_half 0 h

namespace Reparam

omit hh in
theorem u : ang.U (phase t) h = rat.U t h := U_phase t h
omit hh in
theorem w : ang.W (phase t) h = rat.W t h := W_phase t h
omit hh in
theorem ab : ang.ab (phase t) h = rat.ab t h := by simp only [Rays.ab,Rays.Q,Rays.K,u,w]
theorem du : rat.du false t h = ang.du false (phase t) h*deriv phase t := (U_phase_1 t (strip_band hh)).symm
theorem dw : rat.dw false t h = ang.dw false (phase t) h*deriv phase t := (W_phase_1 t (strip_band hh)).symm
theorem dv : rat.du true t h = ang.du true (phase t) h := (U_phase_2 t (strip_band hh)).symm
theorem dx : rat.dw true t h = ang.dw true (phase t) h := (W_phase_2 t (strip_band hh)).symm
theorem cur : ang.cur (phase t) h*deriv phase t = rat.cur t h := by
  rw [ang_good.cur_eq (phase t) (strip_band hh),rat_good.cur_eq t (strip_band hh),
    du t hh,dw t hh,dv t hh,dx t hh,ab,u,w]
  ring
theorem pair (v : ℝ) : ang.pair (phase t) h v*deriv phase t = rat.pair t h v := by
  unfold Rays.pair Rays.common
  rw [←cur t hh]
  simp only [Rays.te,Rays.tor,Rays.ev,Rays.n,Rays.corr,Rays.dy,Rays.shift,
    ab,Rays.Q,Rays.K,Rays.x,Rays.y,u,w,du t hh,dw t hh,Aux.correction]
  ring
end Reparam

theorem A_der : HasDerivAt (fun s => A s h) (rat.cur t h) t := by
  rw [←Reparam.cur t hh]
  exact (odd_der (phase t) hh).comp t (phase_der t).differentiableAt.hasDerivAt

theorem A_end : A 1 h = -A (-1) h := by
  rw [A,A,phase_left,phase_right]
  simpa only [zero_add] using Half.odd 0 hh

omit hh in
theorem phase_smooth : ContDiff ℝ 1 phase :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)

theorem A_smooth : ContDiffAt ℝ 1 (uncurry A) (t,h) :=
  (odd_smooth (phase t) hh).comp (f:=fun p : ℝ×ℝ => (phase p.1,p.2)) (t,h)
    (((phase_smooth.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)

end
end Whole77

/-! # Regularity of the rational density and cancellation of the constant subtraction -/
namespace Whole77
noncomputable section
open Quartic77.Fixed Function MeasureTheory
set_option autoImplicit false
variable {h : ℝ}

theorem h_pos (hh : h ∈ strip) : 0 < h := hh.1

theorem Rays.Regular.pair_smooth {r : Rays} (G : r.Regular) (t : ℝ) (hh : h ∈ strip)
    (hp : h ≤ d+r.y t h ∧ h ≤ d-r.y t h) {v : ℝ → ℝ → ℝ} (hv : ContDiffAt ℝ 1 (uncurry v) (t,h)) :
    ContDiffAt ℝ 1 (fun p : ℝ×ℝ => r.pair p.1 p.2 (v p.1 p.2)) (t,h) := by
  have hb := strip_band hh
  have hq := G.shift_one t hb
  have hn := G.n_one t hb false
  have ha := G.te_one t hb
  have ho := G.tor_one t hb
  have hy : ContDiffAt ℝ 1 (uncurry r.y) (t,h) := (G.y_smooth t hb).of_le (by norm_num)
  have hd := G.dy_one t hb false
  have hu : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => r.common p.1 p.2 (v p.1 p.2)) (t,h) :=
    contDiffAt_const.mul (((G.corr_one t hb false).add (((contDiffAt_const.mul hv).sub hq).mul hn)).add
      ((hq.mul (G.cur_one t hb)).div_const _))
  exact (hu.add ((((ha.add ho).sub hv).mul hd).div (contDiffAt_const.add hy) ((h_pos hh).trans_le hp.1).ne')).sub
    ((((ha.sub ho).add hv).mul hd).div (contDiffAt_const.sub hy) ((h_pos hh).trans_le hp.2).ne')

theorem density_smooth (t : ℝ) (hh : h ∈ strip) : ContDiffAt ℝ 1 (uncurry density) (t,h) :=
  rat_good.pair_smooth t hh (rat_clear t hh) (A_smooth t hh)

theorem density_cont (hh : h ∈ strip) : Continuous (fun t => density t h) :=
  COne.cont (fun t _ h => density_smooth t h) hh

theorem logTerm_smooth (t : ℝ) (hh : h ∈ strip) : ContDiffAt ℝ 1 (uncurry logTerm) (t,h) := by
  have hp := rat_clear t hh
  have hy : ContDiffAt ℝ 1 (uncurry rat.y) (t,h) := (rat_good.y_smooth t (strip_band hh)).of_le (by norm_num)
  have hd := rat_good.dy_one t (strip_band hh) false
  exact (hd.div (contDiffAt_const.add hy) ((h_pos hh).trans_le hp.1).ne').sub
    (hd.div (contDiffAt_const.sub hy) ((h_pos hh).trans_le hp.2).ne')

theorem logTerm_cont (hh : h ∈ strip) : Continuous (fun t => logTerm t h) :=
  COne.cont (fun t _ h => logTerm_smooth t h) hh

theorem logTerm_eq (hh : h ∈ strip) : (∫ t in (-1:ℝ)..1, logTerm t h) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.log (d+rat.y s h)+Real.log (d-rat.y s h))
      (logTerm t h) t := by
    have hy : HasDerivAt (fun s => rat.y s h) (rat.dy false t h) t := rat_good.dy_has t (strip_band hh) false
    have hp := rat_clear t hh
    apply (((hy.const_add d).log ((h_pos hh).trans_le hp.1).ne').add
      ((hy.const_sub d).log ((h_pos hh).trans_le hp.2).ne')).congr_deriv
    unfold logTerm
    ring
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((logTerm_cont hh).intervalIntegrable (-1) 1)
  rw [hv,rat_y_end,sub_neg_eq_add,←sub_eq_add_neg]
  ring

end
end Whole77

/-! # Pairing antipodal contributions to the leading angular integral -/
namespace Whole77
noncomputable section
open Quartic77.Fixed Function
set_option autoImplicit false
local notation "π" => Real.pi
local notation "m" => Chart.m

def paired (t h : ℝ) := ang.pair t h (odd t h)
def compensator (t h : ℝ) := gamma*(ang.ev t h)^2-2*odd t h*ang.shift t h/m
def rate (t h : ℝ) := 2*(gamma*ang.ev t h*(ang.mu false t h-ang.n false t h)-
  (ang.cur t h*ang.shift t h+odd t h*ang.ds false t h)/m)

private theorem cts {f : ℝ → ℝ → ℝ} {h : ℝ} (hf : ∀ t, ContDiffAt ℝ 1 (uncurry f) (t,h)) :
    Continuous (fun t => f t h) :=
  continuous_iff_continuousAt.mpr (fun t => (d1_has (hf t).differentiableAt_one).continuousAt)

variable (t : ℝ) {h : ℝ} (hh : h ∈ strip)
include hh

theorem paired_cont : Continuous (fun t => paired t h) :=
  COne.cont (fun t _ h => ang_good.pair_smooth t h (ang_clear t h) (odd_smooth t h)) hh

theorem rate_der : HasDerivAt (fun s => compensator s h) (rate t h) t := by
  have hu : HasDerivAt (fun s => ang.ev s h) (ang.mu false t h-ang.n false t h) t := by
    have he := ang_good.ev_has t (strip_band hh) false
    rw [show tag false = 0 from rfl,mul_zero,sub_zero] at he
    exact he
  have hs : HasDerivAt (fun s => ang.shift s h) (ang.ds false t h) t := ang_good.shift_has t (strip_band hh) false
  apply (((hu.pow 2).const_mul gamma).sub ((((odd_der t hh).const_mul 2).mul hs).div_const m)).congr_deriv
  unfold rate
  ring

theorem compensator_half : compensator (t+π) h = compensator t h := by
  simp only [compensator,Half.ev,Half.odd t hh,Half.shift]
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
    rw [Rays.ell,Half.dy t hh,Half.y]
    congr 1
    unfold Aux.L d
    ring
  have hu : ang.ell false t h = ang.dy false t h/(d+ang.y t h) := by
    unfold Rays.ell Aux.L d
    rw [add_comm]
  simp only [form_nominal,paired,Rays.pair,Rays.te,Rays.tor,Rays.common,rate,x,
    Rays.mu,Half.dk t hh,Half.corr t hh,Half.dx t hh,Half.ds t hh,Half.n t hh,Half.odd t hh,
    Half.x,Half.ev,Half.ab,Half.shift,ht,hb,hv,hu]
  ring

theorem F_cont : Continuous (fun t => F false t h) := by
  simp_rw [form_nominal]
  have a : Continuous (fun t => ang.corr false t h) := cts fun t => ang_good.corr_one t (strip_band hh) false
  have b : Continuous (fun t => x t h) := cts fun t => (ang_good.x_smooth t (strip_band hh)).of_le (by norm_num)
  have c₁ : Continuous (fun t => ang.du false t h) := cts fun t => ang_good.du_smooth t (strip_band hh) false
  have c₂ : Continuous (fun t => ang.dw false t h) := cts fun t => ang_good.dw_smooth t (strip_band hh) false
  have cx : Continuous (fun t => ang.dx false t h) := (continuous_const.mul c₁).add (continuous_const.mul c₂)
  have cw : Continuous (fun t => ang.dy false t h) := cts fun t => ang_good.dy_one t (strip_band hh) false
  have cy : Continuous (fun t => ang.y t h) := cts fun t => (ang_good.y_smooth t (strip_band hh)).of_le (by norm_num)
  have cu : Continuous (fun t => ang.U t h) := cts fun t => ang_good.U_one t (strip_band hh)
  have cv : Continuous (fun t => ang.W t h) := cts fun t => ang_good.W_one t (strip_band hh)
  have dk : Continuous (fun t => ang.dk false t h) := by unfold Rays.dk Aux.dK; fun_prop
  have el : Continuous (fun t => ang.ell false t h) :=
    cw.div (cy.add continuous_const) (fun t => by
      change ang.y t h+d ≠ 0
      rw [add_comm]
      exact (hh.1.trans_le (ang_clear t hh).1).ne')
  have ab : Continuous (fun t => ang.ab t h) := cts fun t => ang_good.ab_one t (strip_band hh)
  have sh : Continuous (fun t => ang.shift t h) := cts fun t => ang_good.shift_one t (strip_band hh)
  have ds : Continuous (fun t => ang.ds false t h) :=
    (((continuous_const.mul c₁).add (continuous_const.mul c₂)).sub (sh.mul dk)).div
      (cts fun t => ang_good.K_one t (strip_band hh)) (fun t => (ang_good.K_pos t (strip_band hh)).ne')
  have hN (t : ℝ) := (ang_good.ab_pos t (strip_band hh)).ne'
  have mu : Continuous (fun t => ang.mu false t h) :=
    ((n_one false).cont hh).sub ((continuous_const.mul dk).div ab hN)
  have od : Continuous (fun t => odd t h) := cts fun t => odd_smooth t hh
  have ev : Continuous (fun t => ang.ev t h) := cts fun t => ang_good.ev_one t (strip_band hh)
  have bb : Continuous Aux.b := by unfold Aux.b; fun_prop
  have bt : Continuous Aux.T := by unfold Aux.T; fun_prop
  exact ((a.add ((((bb.comp b).mul cx).add ((bt.comp b).mul el)).div ab hN)).sub (sh.mul mu)).add
    ((od.add ev).mul (((continuous_const.mul mu).sub el).sub (ds.div_const _)))

end
end Whole77

/-! # Equality of the angular and projective tests on the full ovals -/
namespace Whole77
noncomputable section
open Quartic77.Fixed MeasureTheory Function Set
set_option autoImplicit false
local notation "π" => Real.pi
variable {h : ℝ} (hh : h ∈ strip)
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
  exact Reparam.pair t hh (odd (phase t) h)

theorem nominal_eq : Full77.Scalar.nominal F h = period h := period_eq hh


end
end Whole77
