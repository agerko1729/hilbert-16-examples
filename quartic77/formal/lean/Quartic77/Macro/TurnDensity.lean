import Quartic77.Macro.TurnBase

/-!
# A bounded divided difference for the density

This avoids computing 1/K when the left contact approaches the ellipse.
-/
namespace Low77.Turn
open Quartic77.Fixed
noncomputable section

def num (i : Bool) (y : ℝ) := a i + b i*y + (c i + beta i)*y^2
def rho (i : Bool) (z k : ℝ) := 1 - k/(C i*z)
def M (i : Bool) (y w : ℝ) :=
  let S := geo 2788 w
  a i*S + b i*y*(1+w*S) + (c i+beta i)*y^2*(1+w*(1+w*S))

theorem P_eq (i : Bool) (y : ℝ) : P i y = y^2788 * num i y := by
  rw [P,EllipseRef77.power_pred,num]
  ring

private theorem identity (i : Bool) (u v g e : ℝ) (h : g*(1-v) = 1-e) :
    num i u - e*num i (u*v) =
    (a i*g+b i*u*(1+v*g)+(c i+beta i)*u^2*(1+v*(1+v*g)))*(1-v) := by
  unfold num
  linear_combination -(a i + b i*u*v + (c i+beta i)*(u*v)^2)*h

theorem rdiff (i : Bool) (u v : ℝ) :
    P i u - P i (u*v) = u^2788*M i u v*(1-v) := by
  rw [P_eq,P_eq,mul_pow,mul_assoc (u^2788),← mul_sub,mul_assoc,M,identity i u v _ _ (geo_id 2788 v)]

theorem D_eq (i : Bool) (F x : ℝ) :
    D i F x = M i (Z i F x) (rho i (Z i F x) (k i F x)) / (C i*(Z i F x)^2) := by
  have hz := Z_pos i F x
  have hk := k_pos i F x
  have hc := C_pos i
  have he : B i x = Z i F x * rho i (Z i F x) (k i F x) := by
    rw [rho,mul_sub,mul_one,← div_div,mul_div_cancel₀ _ hz.ne']
    linarith only [Z_eq i F x]
  have hw : weight F = ((Z i F x)^2788)*(Z i F x)*k i F x := by
    rw [←weight_eq i F x,EllipseRef77.power_m]
    rw [show 2789=2788+1 from rfl,pow_succ]
  rw [D,he,rdiff,hw,show 1-rho i (Z i F x) (k i F x) = k i F x/(C i * Z i F x) by
    rw [rho,sub_sub_cancel]]
  have hp := pow_pos hz 2788
  generalize (Z i F x)^2788 = ω at hp ⊢
  field_simp
end
end Low77.Turn
