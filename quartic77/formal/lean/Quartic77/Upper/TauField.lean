import Quartic77.Upper.TauWord
import Quartic77.Upper.Fast

/-! Relating the input expressions to the chart components. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed
open Chord (Slot)
open Term (extra int)
local infixl:65 " +ₜ " => Term.add
local infixl:65 " -ₜ " => Term.sub
local infixl:70 " *ₜ " => Term.mul

variable (k : Bool) (x y : ℝ)
local notation "z" => Term.val k x y
local notation "ε" => step k
local notation "σ" => sig k
local notation "ν" => (Data.nu:ℝ)
local notation "X" => Fixed.Aux.U x y
local notation "Y" => Fixed.Aux.W x y

theorem one : (Data.a2:ℝ) = 1 := by change ((1:ℚ):ℝ)=_;norm_num
theorem U_eq (a b : Term) : z (U a b) = Fixed.Aux.U (z a) (z b) := rfl
theorem W_eq (a b : Term) : z (W a b) = Fixed.Aux.W (z a) (z b) := rfl
theorem u_eq : z u = X := rfl
theorem w_eq : z w = Y := rfl
theorem Q_eq : z Q = Fixed.Aux.Q X Y := by
  simp only [Q,square,Term.val,u_eq,w_eq,Int.cast_one,Fixed.Aux.Q,pow_two]
theorem K_eq : z K = Fixed.Aux.K X Y := by
  simp only [K,square,Term.val,u_eq,w_eq,Int.cast_one,Fixed.Aux.K,pow_two];rfl
theorem shift_eq (a b : Term) : z (shift a b) = Fixed.Aux.shift (z a) (z b) := rfl
theorem dq_eq (a b : Term) : z (dq a b) = Fixed.Aux.dQ X Y (z a) (z b) := by
  simp only [dq,Term.val,Int.cast_neg,Int.cast_ofNat,u_eq,w_eq,Fixed.Aux.dQ]
theorem dk_eq (a b : Term) : z (dk a b) = Fixed.Aux.dK X Y (z a) (z b) := by
  simp only [dk,Term.val,Int.cast_neg,Int.cast_ofNat,u_eq,w_eq,Fixed.Aux.dK];rfl
theorem T_eq : z T = Fixed.Aux.T x := by
  simp only [T,square,Term.val,base,num,Chord.center,Fixed.Aux.T];ring
theorem om_eq (a b : Term) : z (om a b) = Fixed.Aux.omega X Y (z a) (z b) := by
  simp only [om,square,Term.val,base,num,Chord.center,Fixed.Aux.omega,Fixed.Aux.A1,
    Fixed.Aux.A2,one,pow_two,u_eq,w_eq,dq_eq,dk_eq,Q_eq,Int.cast_one]
theorem corr_eq (a b : Term) : z (corr a b) = Fixed.Aux.correction X Y (z a) (z b) := by
  simp only [corr,Term.val,num,Fixed.Aux.correction,u_eq,w_eq,Q_eq,K_eq]
theorem KS_eq : z KS = Clear.K x y+ε*Fixed.Aux.shift X Y := by
  simp only [KS,Term.val,num,K_eq,shift_eq,u_eq,w_eq];rfl

def Ry (a b : ℝ) := (Clear.K x y+ε*Fixed.Aux.shift X Y)*Clear.dq x y a b + ν*Clear.Q x y*
  (Clear.dk x y a b+ε*Fixed.Aux.shift (Fixed.Aux.U a b) (Fixed.Aux.W a b))
def perturbation (a b : ℝ) :=
  Fixed.Aux.omega X Y (Fixed.Aux.U a b) (Fixed.Aux.W a b) +
    ε*Fixed.Aux.correction X Y (Fixed.Aux.U a b) (Fixed.Aux.W a b)+ε*Fixed.Aux.b x*a
def prod := Clear.Q x y*(Clear.K x y+ε*Fixed.Aux.shift X Y)
def bottom := prod k x y-σ*Fixed.Aux.T x

theorem pristine_eq (a b : Term) : z (pristine a b) = Ry k x y (z a) (z b) := by
  simp only [pristine,Term.val,KS_eq,Q_eq,dq_eq,dk_eq,shift_eq,U_eq,W_eq,num]
  rfl
theorem perturb_eq (a b : Term) : z (perturb a b) = perturbation k x y (z a) (z b) := by
  simp only [perturb,Term.val,square,om_eq,corr_eq,U_eq,W_eq,num,base,Chord.center,
    perturbation,Fixed.Aux.b,Int.cast_zero,zero_sub]
  ring
theorem D_eq : z D = prod k x y := by simp only [D,Term.val,KS_eq,Q_eq];rfl
theorem H_eq : z H = bottom k x y := by simp only [H,Term.val,D_eq,T_eq,num,bottom]
theorem den_eq : z den = prod k x y*bottom k x y := by simp only [den,Term.val,D_eq,H_eq]
theorem nume_eq (a b : Term) : z (nume a b) =
    prod k x y*perturbation k x y (z a) (z b)-Fixed.Aux.T x*Ry k x y (z a) (z b) := by
  simp only [nume,Term.val,D_eq,T_eq,pristine_eq,perturb_eq]
theorem first_eq : first.val true x y = Fixed.Aux.alphaX x y := by
  rw [Clear.CX]
  simp only [first,Term.val,pristine_eq,perturb_eq,num,Int.cast_one,Int.cast_zero]
  rfl
end Tau

end
end Quartic77.Upper
