import Quartic77.Upper.TouchAlpha
import Quartic77.Upper.Clearing

/-! The two partial derivatives of the regular gauge and log shift. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic77.Upper.Clear (tp)
variable (t : ℝ) {h : ℝ} (hh : h ∈ band)
include hh

theorem xd : DifferentiableAt ℝ (uncurry x) (t,h) :=
  ((ang_good.U_one t hh).differentiableAt_one.const_mul c).add
    ((ang_good.W_one t hh).differentiableAt_one.const_mul e)
theorem yd : DifferentiableAt ℝ (uncurry y) (t,h) :=
  ((ang_good.U_one t hh).differentiableAt_one.const_mul (-e)).add
    ((ang_good.W_one t hh).differentiableAt_one.const_mul c)
theorem kd : DifferentiableAt ℝ (uncurry κ) (t,h) := by
  have ht : DifferentiableAt ℝ (fun u : ℝ×ℝ => Aux.T (x u.1 u.2)) (t,h) :=
    (show DifferentiableAt ℝ Aux.T ((uncurry x) (t,h)) by unfold Aux.T;fun_prop).comp (f:=uncurry x) (t,h) (xd t hh)
  exact ((odd_smooth t hh).add (ang_good.ev_one t hh)).differentiableAt_one.sub
    (ht.mul ((ang_good.ab_one t hh).differentiableAt_one.inv (show uncurry ang.ab (t,h) ≠ 0 from (ang_good.ab_pos t hh).ne')))
theorem zd (hl : L t h ≠ 0) : DifferentiableAt ℝ (uncurry Z) (t,h) :=
  ((((yd t hh).add_const d).log hl).add
    ((ang_good.shift_one t hh).differentiableAt_one.mul_const (Chart.m⁻¹))).sub
    ((I_one t hh).differentiableAt_one.const_mul gamma)

theorem dz (hl : L t h ≠ 0) (i : Bool) :
    part i Z t h = ang.ell i t h-gamma*v i t h+gamma*κ t h*tag i := by
  have hl' : row i t h y (atV i t h)+d ≠ 0 := by rw [row_self];exact hl
  have he := ((((ang_good.dy_has t hh i).add_const d).log hl').add
    ((ang_good.shift_has t hh i).div_const Chart.m)).sub ((I_has t hh i).const_mul gamma)
  apply via_row
  apply he.congr_deriv
  simp only [row_self,v,κ,Rays.ell,Aux.L]
  rw [show (Data.d:ℝ) = d from rfl]
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination -(ang.ds i t h*Chart.m⁻¹)*(mul_inv_cancel₀ gp.ne')

def ka (t h : ℝ) := ang.cur t h +
  (Data.g:ℝ)*Chart.m*ang.dq false t h/(Q t h)^2 -
    (tp (x t h)*ang.dx false t h*ang.ab t h -
      Aux.T (x t h)*(ang.dq false t h*K t h+Q t h*ang.dk false t h))/(ang.ab t h)^2

theorem ka_eq : d1 κ t h = ka t h := by
  have hu : HasDerivAt (fun s => x s h) (ang.dx false t h) t :=
    ((ang_good.du_has t hh false).const_mul c).add ((ang_good.dw_has t hh false).const_mul e)
  have hq : HasDerivAt (fun s => Q s h) (ang.dq false t h) t := ang_good.dq_has t hh false
  have hk : HasDerivAt (fun s => K s h) (ang.dk false t h) t := ang_good.dk_has t hh false
  have ht := (Quartic77.Upper.Clear.T_der hu).div (hq.mul hk) (ang_good.ab_pos t hh).ne'
  have hv := (hasDerivAt_const t (-(Data.g:ℝ)*Chart.m)).div hq (ang_good.Q_pos t hh).ne'
  have hg := ((odd_der t hh).add hv).sub ht
  apply (hg.congr_deriv ?_).deriv
  simp only [ka,Pi.mul_apply,Rays.ab]
  ring

end
end Full77.Touch
