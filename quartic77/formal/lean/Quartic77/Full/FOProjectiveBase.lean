import Quartic77.Full.FOHalf
import Quartic77.Full.FOPhase
import Quartic77.Full.FOClear

/-! # Transport of the odd primitive to the rational chart -/
namespace Full77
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
end Full77
