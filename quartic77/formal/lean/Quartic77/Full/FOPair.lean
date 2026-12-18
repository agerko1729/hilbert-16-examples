import Quartic77.Full.FOProjective

/-! # Pairing antipodal contributions to the leading angular integral -/
namespace Full77
noncomputable section
open Quartic77.Fixed Function
set_option autoImplicit false
local notation "π" => Real.pi
local notation "m" => Chart.m

def paired (t h : ℝ) := ang.pair t h (odd t h)
def compensator (t h : ℝ) := gamma*(ang.ev t h)^2-2*odd t h*ang.shift t h/m
def rate (t h : ℝ) := 2*(gamma*ang.ev t h*(ang.mu false t h-ang.n false t h)-
  (ang.cur t h*ang.shift t h+odd t h*ang.ds false t h)/m)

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

end
end Full77
