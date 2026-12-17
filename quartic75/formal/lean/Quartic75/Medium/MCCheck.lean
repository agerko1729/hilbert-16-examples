import Quartic75.Medium.MCModel

/-! # Algebra of the polynomial certificates -/
namespace MidChord.Check
open Poly
open Poly.Model
set_option autoImplicit false

def one := unit 1
def two := unit 2
def threehalf := one + half
def sq (x : Model) := x*x
def arg : Model := exactP [0,S]

/-- The last polynomial supplied is a primitive. Its formal derivative
gives the model for the density, so integration requires no division. -/
structure Sample where
  l : ℤ
  b : ℤ
  k : P
  u : P
  w : P
  prim : P

namespace Sample
def r (s : Sample) : P := diff s.prim
def x (s : Sample) : Model := (literal s.l + literal s.b) * half +
  (literal s.b - literal s.l) * arg * half
def integral (s : Sample) := (s.b-s.l)*(atZ s.prim 1 - atZ s.prim (-1))
end Sample

noncomputable section
variable {t : ℝ}

theorem one_fit : Fits t one 1 := by
  simpa only [one,Int.cast_one] using unit_fits (t:=t) 1
theorem two_fit : Fits t two 2 := by
  simpa only [two,Int.cast_ofNat] using unit_fits (t:=t) 2
theorem threehalf_fit : Fits t threehalf (3/2) := by
  rw [show (3:ℝ)/2=1+1/2 by norm_num]
  exact one_fit.add half_fits

theorem arg_fit : Fits t arg t := by
  simpa only [arg,eval,ev,Int.cast_zero,zero_add,mul_zero,add_zero,mul_div_cancel_right₀ _ Sp.ne'] using
    exact_fits (t:=t) [0,S]

theorem sq_fit {a : Model} {x : ℝ} (ha : Fits t a x) (ht : |t| ≤ 1) :
    Fits t (sq a) (x^2) := by
  rw [pow_two]; exact ha.mul ha ht

theorem Sample.int_eq (s : Sample) :
    (val s.b-val s.l)/2 * (∫ t in (-1:ℝ)..1, eval s.r t) =
      (s.integral:ℝ)/(2*(S:ℝ)^2) := by
  have h : (∫ t in (-1:ℝ)..1, eval s.r t) = eval s.prim 1 - eval s.prim (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => eval_der s.prim t) ((Model.continuous _).intervalIntegrable _ _)
  have h₁ := atZ_ev s.prim 1
  have h₂ := atZ_ev s.prim (-1)
  simp only [Int.cast_neg,Int.cast_one] at h₁ h₂
  rw [h,eval,eval,h₁,h₂,Sample.integral,Int.cast_mul,Int.cast_sub,Int.cast_sub]
  unfold val
  ring

end
end MidChord.Check
