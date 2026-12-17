import Quartic77.Upper.Circular
import Quartic77.Upper.Compact

/-! Lift the derivative of an actual solution to auxiliary coordinates. -/
namespace Quartic77.Upper
open Fixed Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "v" => Concrete.system
variable {P : Plane} {w : ℝ → Plane} {s c t : ℝ}

abbrev xy := Fixed.Aux.toPlane
def rad (P : Plane) := P.1^2+P.2^2
def flow (P : Plane) : Plane := (-Fixed.Aux.alphaY P.1 P.2, Fixed.Aux.alphaX P.1 P.2)

theorem xpos (h : P.2 ≠ 0) : P.2 * (xy P).1 = P.1 := by
  change P.2 * (P.1/P.2) = _
  field_simp

theorem ypos (h : P.2 ≠ 0) : P.2 * (xy P).2 = Y P.2 := by
  change P.2 * (1/P.2-d) = 1-d*P.2
  field_simp

theorem lpos (h : P.2 ≠ 0) : P.2 * Fixed.Aux.L (xy P).2 = 1 := by
  rw [show Fixed.Aux.L (xy P).2=1/P.2 from Fixed.Aux.L_toPlane P]
  field_simp

theorem xl (h : P.2 ≠ 0) : (xy P).1 / Fixed.Aux.L (xy P).2 = P.1 :=
  congrArg Prod.fst (Fixed.Aux.from_to P h)

theorem Rsq (h : P.2 ≠ 0) : R P.1 P.2 = P.2^2 * rad (xy P) := by
  unfold R rad
  rw [mul_add,←mul_pow,←mul_pow,xpos h,ypos h]

theorem first_der {u : Plane} (h : HasDerivAt w u t) : HasDerivAt (fun t => (w t).1) u.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := w t)).comp_hasDerivAt t h
theorem second_der {u : Plane} (h : HasDerivAt w u t) : HasDerivAt (fun t => (w t).2) u.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := w t)).comp_hasDerivAt t h

theorem projected (h : HasDerivAt w (c • v P) t) (ht : w t = P) (hz : P.2 ≠ 0) :
    HasDerivAt (xy ∘ w) ((c*P.2^2) • flow (xy P)) t := by
  have hn : (w t).2 ≠ 0 := by rw [ht]; exact hz
  let X := (xy P).1
  let Y := (xy P).2
  have eq : v P = (P.2^4*(-X*Fixed.Aux.alphaX X Y-Fixed.Aux.L Y*Fixed.Aux.alphaY X Y),
      P.2^4*(-Fixed.Aux.alphaX X Y)) := Fixed.field_projective P.1 P.2 hz
  have hd := (first_der h).div (second_der h) hn
  have he := ((hasDerivAt_const t (1:ℝ)).div (second_der h) hn).sub_const d
  apply (hd.prodMk he).congr_deriv
  rw [eq,ht]
  ext
  · change (c*(_*(-X*_ -Fixed.Aux.L Y*_))*P.2 - P.1*(c*(P.2^4*(-Fixed.Aux.alphaX X Y))))/P.2^2 =
      c*P.2^2*(-Fixed.Aux.alphaY X Y)
    rw [←xpos hz]
    have hl : P.2*Fixed.Aux.L Y = 1 := lpos hz
    change (c*(P.2^4*(-X*Fixed.Aux.alphaX X Y -Fixed.Aux.L Y*Fixed.Aux.alphaY X Y))*P.2 -
      P.2*X*(c*(P.2^4*(-Fixed.Aux.alphaX X Y))))/P.2^2 = _
    rw [div_eq_iff (pow_ne_zero _ hz)]
    linear_combination -c*P.2^4*Fixed.Aux.alphaY X Y*hl
  · change (0*P.2 - 1*(c*(P.2^4*(-Fixed.Aux.alphaX X Y))))/P.2^2 = c*P.2^2*Fixed.Aux.alphaX X Y
    field_simp;ring

theorem radius_der {u : Plane} (h : HasDerivAt w u t) (ht : w t = P) :
    HasDerivAt (rad ∘ w) (2*(P.1*u.1+P.2*u.2)) t := by
  apply (((first_der h).pow 2).add ((second_der h).pow 2)).congr_deriv
  rw [ht]
  ring

end
end Quartic77.Upper
