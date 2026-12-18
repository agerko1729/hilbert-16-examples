import Quartic77.Upper.Primitive
import Quartic77.Macro.Calibration
import Quartic77.Macro.RCFormula

/-! The primitive at opposite ends of the ellipse and the exact calibration. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

namespace Ell
open Clear
open EllipseRef77 (zu zw A)
open Set MeasureTheory
local notation "a₀" => (Data.a0:ℝ)
local notation "a₁" => (Data.a1:ℝ)
local notation "a₂" => (Data.a2:ℝ)
local notation "a₃" => (Data.a3:ℝ)
local notation "a₄" => (Data.a4:ℝ)
local notation "a₅" => (Data.a5:ℝ)

open EllipseRef77 (quad moment moment2 power_pred power_m)

theorem integrate_row {B h x : ℝ} (hb : 0 < B) (hr : 0 < quad B h x) (a b : ℝ) :
    (∫ t in (0:ℝ)..x, value a b (quad B h t)) =
      A^2788*x*(a*moment (B/A) (quad B h x/A)+ A*b*moment2 (B/A) (quad B h x/A)) := by
  have ha := EllipseRef77.A_pos
  have cn : Continuous (quad B h) := by unfold quad;fun_prop
  have eq : (∫ t in (0:ℝ)..x, (quad B h t)^2788) = x*moment (B/A) (quad B h x/A)*A^2788 := by
    apply (div_eq_iff (pow_ne_zero 2788 ha.ne')).mp
    have he := EllipseRef77.quad_scale B h x (Chart.m-1)
    change (∫ t in (0:ℝ)..x, (quad B h t/A)^(Chart.m-1:ℝ)) = x*moment _ _ at he
    simp only [power_pred,div_pow,intervalIntegral.integral_div] at he
    exact he
  have eq' : (∫ t in (0:ℝ)..x, (quad B h t)^2789) = x*moment2 (B/A) (quad B h x/A)*A^2789 := by
    apply (div_eq_iff (pow_ne_zero 2789 ha.ne')).mp
    have he := EllipseRef77.quad_scale B h x Chart.m
    rw [←EllipseRef77.moment2_integral (div_pos hb ha) (div_pos hr ha)] at he
    simp only [power_m,div_pow,intervalIntegral.integral_div] at he
    exact he
  have hv (t : ℝ) : value a b (quad B h t) = a*(quad B h t)^2788+b*(quad B h t)^2789 := by
    unfold value; ring
  simp_rw [hv]
  have hi (c : ℝ) (n : ℕ) : IntervalIntegrable (fun t => c*quad B h t^n) volume 0 x :=
    (continuous_const.mul (cn.pow n)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi a 2788) (hi b 2789),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,eq,eq']
  ring

theorem root_value (j : Bool) : prim (root j) (-d) = -A^2788 * EllipseRef77.ep j := by
  let x := root j
  let u := U x (-d)
  let w := V x (-d)
  let r := EllipseRef77.rho j
  have hq : 0 < Q x (-d) := EllipseRef77.epX_Q_pos j
  have hk : K x (-d) = 0 := EllipseRef77.epX_K j
  have hu : Q x (-d) = zu u := (EllipseRef77.epX_Q j).1
  have hw : Q x (-d) = zw w := (EllipseRef77.epX_Q j).2
  have ha := EllipseRef77.A_pos
  have cu : liftU u = A^2788*u*(a₃*moment 1 r + A*(a₄+a₅*A)*moment2 1 r) := by
    have hh : 0 < zu u := hq.trans_eq hu
    rw [EllipseRef77.zu_eq] at hh
    have he := integrate_row ha hh a₃ (a₄+a₅*A)
    rw [←EllipseRef77.zu_eq,←hu,div_self ha.ne'] at he
    exact he
  have cw : liftW w = A^2788*w*(a₀*moment (B/A) r + A*(a₁+a₂*B)*moment2 (B/A) r) := by
    have hh : 0 < zw w := hq.trans_eq hw
    rw [EllipseRef77.zw_eq] at hh
    have he := integrate_row EllipseRef77.L_pos hh a₀ (a₁+a₂*B)
    rw [←EllipseRef77.zw_eq,←hw] at he
    exact he
  have he : Q x (-d)^2788 = A^2788 * r^(Chart.m-1:ℝ) := by
    rw [power_pred,←mul_pow,show A*r = Q x (-d) from mul_div_cancel₀ _ ha.ne']
  change liftW w-liftU u-K x (-d)*_-ν*(Q x (-d)^2788*Fixed.Aux.T x) =
    -A^2788 * (u*(a₃*moment 1 r+A*(a₄+a₅*A)*moment2 1 r) -
      w*(a₀*moment (B/A) r+A*(a₁+a₂*B)*moment2 (B/A) r)+r^(Chart.m-1:ℝ)*Fixed.Aux.T x/Chart.m)
  rw [cu,cw,hk,he,nu_real,Chart.m_eq]
  ring

theorem lower : dec 30140 ≤ prim (root true) (-d) - prim (root false) (-d) := by
  have h : 9/10 ≤ A := by
    unfold A
    have he : 1/q ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by linarith only [Chart.q_bounds.1])
    linarith only [he]
  have ht : dec 140 ≤ A^2788 := calc
    dec 140 ≤ ((9/10:ℝ)^20)^140 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (9/10:ℝ)^2800 := (pow_mul _ 20 140).symm
    _ ≤ (9/10:ℝ)^2788 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ ≤ A^2788 := pow_le_pow_left₀ (by norm_num) h _
  have he : EllipseRef77.reference = -dec 30000 := by rw [EllipseRef77.reference_value,dec,one_div_pow]
  rw [root_value,root_value,←mul_sub]
  change dec 30140 ≤ -A^2788 * EllipseRef77.reference
  rw [he,neg_mul_neg,show dec 30140 = dec 140*dec 30000 from dec_add 140 30000]
  exact mul_le_mul_of_nonneg_right ht (dec_pos _).le

end Ell

end
end Quartic77.Upper
