import Quartic75.Low.LOEnd
import Quartic75.Late.LLWallPanel

/-! # Coefficients in the partial fraction expansion of the cut density -/
namespace LowChord.Fractions
open Quartic75
noncomputable section
set_option autoImplicit false

def Z0 : ℝ := Q 0
def root := Real.sqrt Z0

/- Numerator after removal of the exact term g m / Q. -/
def v0 : ℝ := (Data.e:ℝ)*(Data.a0:ℝ) - (Data.c:ℝ)*(Data.a3:ℝ) - 2*(Data.g:ℝ)*Dyadic.Contact.b - (Data.t1:ℝ)/Chart.m
def v1 : ℝ := 2*(Data.g:ℝ)*Dyadic.Contact.a
def v2 : ℝ := -3*(Data.t3:ℝ)/Chart.m
def v4 : ℝ := -5*(Data.t5:ℝ)/Chart.m
def b0 : ℝ := (Data.e:ℝ)*(Data.a1:ℝ) - (Data.c:ℝ)*(Data.a4:ℝ) + ((Data.e:ℝ)*(Data.a2:ℝ)-(Data.c:ℝ)*(Data.a5:ℝ))*Z0
def b1 : ℝ := -(Data.d:ℝ)*((Data.c:ℝ)*(Data.a2:ℝ)+(Data.e:ℝ)*(Data.a5:ℝ))
def bn : ℝ := 2*(1-1/Chart.m)
def n0 : ℝ := v0*Z0 + b0*Z0^2
def n1 : ℝ := v1*Z0 + b1*Z0^2 + bn*(Data.t0:ℝ)
def n2 : ℝ := v2*Z0 - v0 - 2*b0*Z0 + bn*(Data.t1:ℝ)
def n3 : ℝ := -v1-2*b1*Z0
def n4 : ℝ := v4*Z0 - v2 + b0 + bn*(Data.t3:ℝ)
def n5 : ℝ := b1
def n6 : ℝ := -v4+bn*(Data.t5:ℝ)
def N (t : ℝ) : ℝ := n0 + t*(n1 + t*(n2 + t*(n3 + t*(n4 + t*(n5 + t*n6)))))

/- Residues at K = 0 and the affine numerator of the two poles. -/
def sl : ℝ := (N (epX false))/(Dyadic.Contact.a*((epX true)-(epX false))*(Q (epX false))^2)
def sr : ℝ := -(N (epX true))/(Dyadic.Contact.a*((epX true)-(epX false))*(Q (epX true))^2)
def cl : ℝ := Dyadic.Contact.a*(sl*(epX true)+sr*(epX false))
def cr : ℝ := -Dyadic.Contact.a*(sl+sr)

/- Polynomial quotient after subtraction of the poles. -/
def y4 : ℝ := -n6/Dyadic.Contact.a
def y3 : ℝ := (2*Dyadic.Contact.b*y4+cr-n5)/Dyadic.Contact.a
def y2 : ℝ := (2*Dyadic.Contact.b*y3+(K 0)*y4+cl-n4)/Dyadic.Contact.a
def y1 : ℝ := (2*Dyadic.Contact.b*y2+(K 0)*y3-2*Z0*cr-n3)/Dyadic.Contact.a
def y0 : ℝ := (2*Dyadic.Contact.b*y1+(K 0)*y2-2*Z0*cl-n2)/Dyadic.Contact.a

/- Coefficients of the regular primitive. -/
def d0 : ℝ := y0/Z0 - Z0*y4
def d2 : ℝ := y2+2*Z0*y4
def l0 : ℝ := (d0+d2)/2
def l1 : ℝ := (y1+Z0*y3)/2+Chart.m*(Data.g:ℝ)
def l2 : ℝ := y3/2
def l3 : ℝ := (d0-d2)/(2*2*root)

def S (t : ℝ) := y0+t*(y1+t*(y2+t*(y3+t*y4)))
def regular (t : ℝ) := y4*t+(l0*t+l1)/Q t + l2*Real.log (Q t) +
  l3*(Real.log (root+t)-Real.log (root-t))
def primitive (t : ℝ) := regular t + sl*Real.log (t-epX false) + sr*Real.log (epX true-t)

theorem Z0p : 0 < Z0 := (by norm_num : (0:ℝ)<933/1000).trans Chart.wall_at_zero.1
theorem root_sq : root^2 = Z0 := Real.sq_sqrt Z0p.le
theorem root_pos : 0 < root := Real.sqrt_pos.mpr Z0p
theorem Qpoly (t : ℝ) : Q t = Z0-t^2 := by
  rw [Z0,Q_eq t,Q_eq 0]
  ring

theorem N_eq (t : ℝ) : N t = (LateChord.omega t-T' t/Chart.m)*Q t -
    (1-1/Chart.m)*Aux.T t*Q' t := by
  rw [LateChord.omega_eq]
  simp only [N,n0,n1,n2,n3,n4,n5,n6,v0,v1,v2,v4,b0,b1,bn,Qpoly t,Q',K',T',Aux.T,
    Dyadic.ChordForm.wallU,Dyadic.ChordForm.wallW,Aux.U,Aux.W,Aux.A1,Aux.A2]
  ring

end
end LowChord.Fractions
