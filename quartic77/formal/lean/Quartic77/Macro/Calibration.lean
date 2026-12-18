import Quartic77.Reference
import Quartic77.Moment
import Quartic77.Macro.RCFormulaMoment

/-!
# The calibrated residue in the real contour integral

The real functions used for the ellipse reference evaluate to rational
moments at the two rational contacts. This identifies the coefficient
in the limiting central test with the checked calibration target.
-/

namespace EllipseRef77
open Quartic77 Fixed
open Quartic77.Fixed.Dyadic
noncomputable section

theorem cast_A : (Concrete.A:ℝ) = A := by
  unfold Concrete.A A
  push_cast
  rfl

theorem cast_ell : (Concrete.ell:ℝ) = L := by
  unfold Concrete.ell L
  push_cast
  rfl

def xq (j : Bool) : ℚ := if j then Concrete.xp else Input.xm

theorem cast_xq (j : Bool) : (xq j:ℝ) = epX j := by cases j <;> rfl

theorem cast_r (j : Bool) : (Concrete.r (xq j):ℝ) = rho j := by
  unfold Concrete.r rho
  rw [Rat.cast_div,cast_A,Contact.wallQ,cast_xq]

theorem power_pred (x : ℝ) : x^(Chart.m-1:ℝ) = x^(2788:ℕ) := by
  rw [Chart.m_eq,show (2789:ℝ)-1=(2788:ℕ) by norm_num,Real.rpow_natCast]

theorem power_m (x : ℝ) : x^Chart.m = x^(2789:ℕ) := by
  rw [Chart.m_eq,show (2789:ℝ)=(2789:ℕ) by norm_num, Real.rpow_natCast]

theorem moment_real (k r : ℚ) : (Concrete.moment k r 2788:ℝ) = moment k r := by
  rw [Concrete.moment_integral]
  unfold Concrete.integral Concrete.quadratic moment
  simp only [power_pred]

theorem moment2_real (k r : ℚ) (hk : 0 < (k:ℝ)) (hr : 0 < (r:ℝ)) :
    (Concrete.moment k r 2789:ℝ) = moment2 k r := by
  rw [Concrete.moment_integral,moment2_integral hk hr]
  unfold Concrete.integral Concrete.quadratic
  simp only [power_m]

theorem ep_real (j : Bool) :
    ep j = ((Concrete.base (xq j) + (Concrete.r (xq j))^2788*Concrete.t0/2789:ℚ):ℝ) := by
  have hk : 0 < ((Concrete.ell/Concrete.A:ℚ):ℝ) := by
    rw [Rat.cast_div,cast_ell,cast_A]
    exact div_pos L_pos A_pos
  have hr : 0 < (Concrete.r (xq j):ℝ) := by rw [cast_r]; exact rho_pos j
  have h₁ := moment2_real _ _ hk hr
  have h₂ := moment2_real 1 _ (by norm_num) hr
  unfold ep Concrete.base
  simp only [Rat.cast_neg,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    moment_real,h₁,h₂,cast_r,cast_A,cast_ell,Contact.wallU,Contact.wallW,cast_xq,
    Rat.cast_one,power_pred]
  simp only [ChordForm.wallU,ChordForm.wallW,Quartic77.Fixed.Aux.T,Chart.m_eq]
  simp only [show Data.a0=Input.a0 from rfl,show Data.a1=Input.a1 from rfl,
    show Data.a2=Input.a2 from rfl,show Data.a3=Input.a3 from rfl,
    show Data.a4=Input.a4 from rfl,show Data.a5=Input.a5 from rfl,
    show Data.t0=Concrete.t0 from rfl,show Data.t1=Input.t1 from rfl,
    show Data.t3=Input.t3 from rfl,show Data.t5=Input.t5 from rfl]
  ring

theorem reference_eq_target : reference = (Concrete.target:ℝ) := by
  unfold reference
  rw [ep_real,ep_real,← Rat.cast_sub]
  have h := Concrete.reference_eq_target
  unfold Concrete.coeff at h
  congr 1
  simp only [xq,if_true,Bool.false_eq_true,if_false]
  linear_combination h

theorem reference_value : reference = -(1/(10:ℝ)^30000) := by
  rw [reference_eq_target,Concrete.target]
  push_cast
  rfl

end
end EllipseRef77
