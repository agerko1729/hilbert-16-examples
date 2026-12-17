import Quartic77.Upper.ClearSize
import Quartic77.Upper.Length

/-! The vanishing period and oscillation on a single circuit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace ChartLoop
open MeasureTheory Clear
open Cap77 (eps sigma sigma_pos sigma_le)
variable {Γ : Set Plane} (l : ChartLoop Γ)
def sumJ (t : ℝ) := J (l.z t).1 (l.z t).2
def Rerr (t : ℝ) := err (l.z t).1 (l.z t).2 (l.V t).1 (l.V t).2
theorem null (t : ℝ) : Fixed.Aux.alpha (l.z t).1 (l.z t).2 (l.V t).1 (l.V t).2 = 0 := by
  rw [Fixed.Aux.alpha_linear,l.speed t]
  dsimp [flow]
  ring
theorem sumJ_der (t : ℝ) : HasDerivAt l.sumJ (2789*sigma*l.Rerr t) t :=
  J_der (first_der (l.der t)) (second_der (l.der t)) (l.off t) (l.null t)

theorem Rerr_c : Continuous l.Rerr := by
  have h := l.toLoop.continuous
  have hv := l.cont
  have hL : Continuous (fun t => Fixed.Aux.L (l.z t).2) := h.snd.add continuous_const
  have hw : Continuous (fun t => W (l.z t).2) := Real.continuous_exp.comp (continuous_const.mul (hL.log l.off))
  unfold Rerr err rem z Q tp rho dq Fixed.Chart.Q Fixed.Aux.omegaStar
    Fixed.Aux.correction Fixed.Aux.omega Fixed.Aux.A1 Fixed.Aux.A2 Fixed.Aux.K Fixed.Aux.Q
    Fixed.Aux.dQ Fixed.Aux.dK Fixed.Aux.b Fixed.Aux.T Fixed.Aux.U Fixed.Aux.W
  fun_prop

theorem period (u v : ℝ) :
    2789*sigma*(∫ t in u..v, l.Rerr t) = l.sumJ v-l.sumJ u := by
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => l.sumJ_der t)
    ((continuous_const.mul l.Rerr_c).intervalIntegrable _ _)

theorem vanishes : (∫ t in (0:ℝ)..l.T, l.Rerr t) = 0 := by
  have he := l.period 0 l.T
  simp only [sumJ,l.toLoop.ends,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) sigma_pos.ne')

theorem period_bound {u v M : ℝ} {g : ℝ → ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l.T)
    (hc : Continuous g) (hM : 0 ≤ M) (hb : ∀ t ∈ Icc u v, |g t| ≤ M*l.rate t) :
    |∫ t in u..v, g t| ≤ M*48 := by
  have hh := intervalIntegral.integral_mono_interval hu huv hv
    (ae_of_all _ l.rate_nn) (l.rate_c.intervalIntegrable (μ:=volume) _ _)
  calc
    _ ≤ (∫ t in u..v, |g t|) := intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ (∫ t in u..v, M*l.rate t) := intervalIntegral.integral_mono_on huv
      (hc.abs.intervalIntegrable _ _) ((continuous_const.mul l.rate_c).intervalIntegrable _ _) hb
    _ ≤ M*48 := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hh.trans l.length) hM

theorem in_period (s : ℝ) : ∃ t ∈ Icc 0 l.T, l.z t = l.z s := by
  have he := l.toLoop.cover 0
  rw [zero_add] at he
  have hh : l.z s ∈ l.z '' Icc 0 l.T := by rw [he];exact mem_range_self s
  exact hh

theorem oscJ_aux {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l.T) :
    |l.sumJ v-l.sumJ u| ≤ 5000000000*eps := by
  have h (t : ℝ) (_ : t ∈ Icc u v) : |l.Rerr t| ≤ 30000*l.rate t := by
    apply ((l.inside t).errb _ _).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [(l.inside t).Wz (l.off t) 2787]) (l.rate_nn t)
  have hj := l.period_bound hu huv hv l.Rerr_c (by norm_num) h
  rw [←l.period u v,abs_mul,abs_of_pos (mul_pos (by norm_num) sigma_pos)]
  have ht := mul_le_mul_of_nonneg_left hj sigma_pos.le
  linarith only [ht,sigma_le,sigma_pos]

theorem oscJ (u v : ℝ) : |l.sumJ v-l.sumJ u| ≤ 5000000000*eps := by
  obtain ⟨a,ha,ha'⟩ := l.in_period u
  obtain ⟨b,hb,hb'⟩ := l.in_period v
  have hh : |l.sumJ b-l.sumJ a| ≤ 5000000000*eps := by
    rcases le_total a b with h|h
    · exact l.oscJ_aux ha.1 h hb.2
    · rw [abs_sub_comm];exact l.oscJ_aux hb.1 h ha.2
  simpa only [sumJ,ha',hb'] using hh
end ChartLoop

end
end Quartic77.Upper
