import Quartic77.Upper.Height

/-! The regular differential form has zero period on any periodic orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Clear
open Cap77 (eps sigma)
def actual (x y : ℝ) := Fixed.Aux.fstar x y+eps*Real.log (L y)
theorem Safe.ks {x y : ℝ} (h : Safe x y) : Ks x y ≠ 0 := abs_pos.mp ((dec_pos _).trans h.lowerKs)
theorem Safe.nzH {x y : ℝ} (h : Safe x y) : H x y ≠ 0 := abs_pos.mp ((dec_pos _).trans h.lowerH)
theorem actual_der {x y : ℝ → ℝ} {a b t : ℝ} (h : Safe (x t) (y t))
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hn : Fixed.Aux.alpha (x t) (y t) a b = 0) :
    HasDerivAt (fun s => actual (x s) (y s)) (sigma*Fixed.Aux.theta (x t) (y t) a b) t := by
  have he := Fixed.Aux.fstar_derivative hx hy h.posQ.ne' h.ks
  have hv := ((hy.add_const (Fixed.Data.d:ℝ)).log h.off).const_mul eps
  apply (he.add hv).congr_deriv
  rw [Cap77.alpha_eq _ _ _ _ h.posQ.ne' h.ks h.nzH] at hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left h.nzH)
end Clear

namespace ChartLoop
open Clear MeasureTheory
variable {Γ : Set Plane} (l : ChartLoop Γ) (hp : PeriodicOrbit Concrete.system Γ)
def turn (t : ℝ) := Fixed.Aux.theta (l.x t) (l.y t) (l.V t).1 (l.V t).2
theorem turn_der (hp : PeriodicOrbit Concrete.system Γ) (t : ℝ) :
    HasDerivAt (fun s => actual (l.x s) (l.y s)) (Cap77.sigma*l.turn t) t :=
  actual_der (l.safe hp t) (first_der (l.der t)) (second_der (l.der t)) (l.null t)

theorem turn_cont (hp : PeriodicOrbit Concrete.system Γ) : Continuous l.turn := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hu : ContinuousAt l.x t := (first_der (l.der t)).continuousAt
  have hw : ContinuousAt l.y t := (second_der (l.der t)).continuousAt
  have ha : ContinuousAt (fun s => (l.V s).1) t := l.cont.fst.continuousAt
  have hb : ContinuousAt (fun s => (l.V s).2) t := l.cont.snd.continuousAt
  have h := l.safe hp t
  have hg := h.posQ.ne'
  have hk := h.ks
  have hn := h.nzH
  unfold turn Fixed.Aux.theta Fixed.Aux.thetaDen Fixed.Aux.dfstar
  simp only [Fixed.Aux.omegaStar, Fixed.Aux.omega, Fixed.Aux.correction, Fixed.Aux.A1, Fixed.Aux.A2,
    Fixed.Aux.dKstar, Fixed.Aux.dK, Fixed.Aux.dQ, Fixed.Aux.Kstar, Fixed.Aux.shift, Fixed.Aux.K,
    Fixed.Aux.Q,Fixed.Aux.b, Fixed.Aux.T,Fixed.Aux.U,Fixed.Aux.W]
  fun_prop (disch := first | exact hg | exact hk | exact hn)

theorem turn_zero (hp : PeriodicOrbit Concrete.system Γ) : (∫ t in (0:ℝ)..l.T, l.turn t) = 0 := by
  have hh := (l.turn_cont hp).intervalIntegrable (μ:=volume) 0 l.T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => l.turn_der hp t)
    (hh.const_mul Cap77.sigma)
  simp only [intervalIntegral.integral_const_mul,x,y,l.toLoop.ends,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left Cap77.sigma_pos.ne'
end ChartLoop

end
end Quartic77.Upper
