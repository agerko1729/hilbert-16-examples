import Quartic77.Exterior.Sharp
import Quartic77.Macro.LOContact
import Quartic77.Macro.LOCut

/- Adapted from Quartic75.Low.LOEndBase, LOWallCoeff, LOWallFrac and LOWallIntegral. -/

/-! # The two zeros of the ellipse on the cut -/
namespace Low77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
export EllipseRef77 (epX)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

theorem Q_eq (s : ℝ) : Q s = 1-(Data.d:ℝ)^2-s^2 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  ring
theorem K_eq (s : ℝ) : K s = K 0+2*Contact.b*s-Contact.a*s^2 := by
  unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.b Contact.a
  ring

set_option maxRecDepth 65536 in
theorem ep_left : -123387309848/10^12 ≤ epX false ∧ epX false ≤ -123387309847/10^12 := by
  have hl : -123387309848/10^12 ≤ Quartic77.Input.xm := by decide +kernel
  have hr : Quartic77.Input.xm ≤ -123387309847/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

set_option maxRecDepth 65536 in
theorem ep_right : 932940742316/10^12 ≤ epX true ∧ epX true ≤ 932940742317/10^12 := by
  have hl : 932940742316/10^12 ≤ Quartic77.Concrete.xp := by decide +kernel
  have hr : Quartic77.Concrete.xp ≤ 932940742317/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

set_option maxRecDepth 65536 in
theorem a_range : 2182054173186/10^12 ≤ Contact.a ∧ Contact.a ≤ 2182054173187/10^12 := by
  have hl : 2182054173186/10^12 ≤ Data.p*Data.c^2+Data.q*Data.e^2 := by decide +kernel
  have hr : Data.p*Data.c^2+Data.q*Data.e^2 ≤ 2182054173187/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

set_option maxRecDepth 65536 in
theorem b_range : 883244722867/10^12 ≤ Contact.b ∧ Contact.b ≤ 883244722868/10^12 := by
  have hl : 883244722867/10^12 ≤ (Data.q-Data.p)*Data.c*Data.e*Data.d := by decide +kernel
  have hr : (Data.q-Data.p)*Data.c*Data.e*Data.d ≤ 883244722868/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem ep_order : epX false < epX true := by
  have h := Quartic77.Concrete.cut_order
  have hl : Quartic77.Input.xm < Quartic77.Concrete.xp := by linarith only [h.1,h.2.2.2]
  change (Quartic77.Input.xm:ℝ) < (Quartic77.Concrete.xp:ℝ)
  exact Rat.cast_lt.mpr hl

theorem K_split (s : ℝ) : K s = Contact.a*(s-epX false)*(epX true-s) := by
  have h₁ := EllipseRef77.epX_K false
  have h₂ := EllipseRef77.epX_K true
  change K _ = 0 at h₁ h₂
  rw [K_eq] at h₁ h₂ ⊢
  have hid : (epX true-epX false)*(2*Contact.b-Contact.a*(epX true+epX false)) = 0 := by
    linear_combination h₂-h₁
  have h := (mul_eq_zero.mp hid).resolve_left (sub_pos.mpr ep_order).ne'
  linear_combination h₁ + (s-epX false)*h

end
end Low77

/-! # Coefficients in the partial fraction expansion of the cut density -/
namespace Low77.Fractions
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

def Z0 : ℝ := Q 0
def root := Real.sqrt Z0

/- Numerator after removal of the exact term g m / Q. -/
def v0 : ℝ := (Data.e:ℝ)*(Data.a0:ℝ) - (Data.c:ℝ)*(Data.a3:ℝ) - 2*(Data.g:ℝ)*Quartic77.Fixed.Dyadic.Contact.b - (Data.t1:ℝ)/Chart.m
def v1 : ℝ := 2*(Data.g:ℝ)*Quartic77.Fixed.Dyadic.Contact.a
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
def sl : ℝ := (N (epX false))/(Quartic77.Fixed.Dyadic.Contact.a*((epX true)-(epX false))*(Q (epX false))^2)
def sr : ℝ := -(N (epX true))/(Quartic77.Fixed.Dyadic.Contact.a*((epX true)-(epX false))*(Q (epX true))^2)
def cl : ℝ := Quartic77.Fixed.Dyadic.Contact.a*(sl*(epX true)+sr*(epX false))
def cr : ℝ := -Quartic77.Fixed.Dyadic.Contact.a*(sl+sr)

/- Polynomial quotient after subtraction of the poles. -/
def y4 : ℝ := -n6/Quartic77.Fixed.Dyadic.Contact.a
def y3 : ℝ := (2*Quartic77.Fixed.Dyadic.Contact.b*y4+cr-n5)/Quartic77.Fixed.Dyadic.Contact.a
def y2 : ℝ := (2*Quartic77.Fixed.Dyadic.Contact.b*y3+(K 0)*y4+cl-n4)/Quartic77.Fixed.Dyadic.Contact.a
def y1 : ℝ := (2*Quartic77.Fixed.Dyadic.Contact.b*y2+(K 0)*y3-2*Z0*cr-n3)/Quartic77.Fixed.Dyadic.Contact.a
def y0 : ℝ := (2*Quartic77.Fixed.Dyadic.Contact.b*y1+(K 0)*y2-2*Z0*cl-n2)/Quartic77.Fixed.Dyadic.Contact.a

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

theorem Z0p : 0 < Z0 := by
  rw [Z0,Q_eq]
  change 0 < 1-Peak77.d^2-0^2
  nlinarith only [Peak77.d_bounds.1,Peak77.d_bounds.2]
theorem root_sq : root^2 = Z0 := Real.sq_sqrt Z0p.le
theorem root_pos : 0 < root := Real.sqrt_pos.mpr Z0p
theorem Qpoly (t : ℝ) : Q t = Z0-t^2 := by
  rw [Z0,Q_eq t,Q_eq 0]
  ring

theorem N_eq (t : ℝ) : N t = (Late77.omega t-T' t/Chart.m)*Q t -
    (1-1/Chart.m)*Aux.T t*Q' t := by
  rw [Late77.omega_eq]
  simp only [N,n0,n1,n2,n3,n4,n5,n6,v0,v1,v2,v4,b0,b1,bn,Qpoly t,Q',K',T',Aux.T,
    Quartic77.Fixed.Dyadic.ChordForm.wallU,Quartic77.Fixed.Dyadic.ChordForm.wallW,Aux.U,Aux.W,Aux.A1,Aux.A2]
  ring

end
end Low77.Fractions

/-! # Removal of the two ellipse poles from the cut density -/
namespace Low77.Fractions
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

private def rem0 := n0-K 0*y0-cl*Z0^2
private def rem1 := n1-K 0*y1-2*Quartic77.Fixed.Dyadic.Contact.b*y0-cr*Z0^2

private theorem rem_eq (t : ℝ) :
    N t - K t*S t - (cl+cr*t)*Q t^2 = rem0+t*rem1 := by
  have hn := Quartic77.Fixed.Dyadic.Contact.a_pos.ne'
  have h4 := (eq_div_iff hn).mp (show y4 = -n6/Quartic77.Fixed.Dyadic.Contact.a from rfl)
  have h3 := (eq_div_iff hn).mp (show y3 = (2*Quartic77.Fixed.Dyadic.Contact.b*y4+cr-n5)/Quartic77.Fixed.Dyadic.Contact.a from rfl)
  have h2 := (eq_div_iff hn).mp (show y2 = (2*Quartic77.Fixed.Dyadic.Contact.b*y3+K 0*y4+cl-n4)/Quartic77.Fixed.Dyadic.Contact.a from rfl)
  have h1 := (eq_div_iff hn).mp (show y1 = (2*Quartic77.Fixed.Dyadic.Contact.b*y2+K 0*y3-2*Z0*cr-n3)/Quartic77.Fixed.Dyadic.Contact.a from rfl)
  have h0 := (eq_div_iff hn).mp (show y0 = (2*Quartic77.Fixed.Dyadic.Contact.b*y1+K 0*y2-2*Z0*cl-n2)/Quartic77.Fixed.Dyadic.Contact.a from rfl)
  rw [N,S,Qpoly,K_eq t,rem0,rem1]
  linear_combination t^6*h4 + t^5*h3 + t^4*h2 + t^3*h1 + t^2*h0

theorem affine (t : ℝ) : cl+cr*t =
    Quartic77.Fixed.Dyadic.Contact.a*(sl*(epX true-t)-sr*(t-epX false)) := by
  unfold cl cr
  ring

private theorem pole (j : Bool) : rem0+epX j*rem1 = 0 := by
  rw [← rem_eq,show K (epX j)=0 from EllipseRef77.epX_K j,zero_mul,sub_zero,affine]
  have ha := Quartic77.Fixed.Dyadic.Contact.a_pos.ne'
  have he := (sub_pos.mpr ep_order).ne'
  have hq : Q (epX j) ≠ 0 := (EllipseRef77.epX_Q_pos j).ne'
  cases j
  · rw [sub_self,mul_zero,sub_zero,sl]
    field_simp
    ring
  · rw [sub_self,mul_zero,zero_sub,sr]
    field_simp
    ring

theorem divided (t : ℝ) : N t = K t*S t + (cl+cr*t)*Q t^2 := by
  have hh : (epX true-epX false)*rem1 = 0 := by
    linear_combination pole true - pole false
  have h₁ := (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr ep_order).ne'
  have h₀ := pole false
  rw [h₁,mul_zero,add_zero] at h₀
  have h := rem_eq t
  rw [h₀,h₁,mul_zero,add_zero] at h
  linarith only [h]

variable {t : ℝ}

theorem distances (hk : 0 < K t) : 0 < t-epX false ∧ 0 < epX true-t := by
  rw [K_split,mul_assoc] at hk
  rcases mul_pos_iff.mp (pos_of_mul_pos_right hk Quartic77.Fixed.Dyadic.Contact.a_pos.le) with h|h
  · exact h
  · linarith only [h.1,h.2,ep_order]

theorem R_split (hq : 0 < Q t) (hk : 0 < K t) :
    R t = (S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2 + sl/(t-epX false) - sr/(epX true-t) := by
  have h₁ : R t = N t / (K t*Q t^2) - (Data.g:ℝ)*Chart.m*Q' t/Q t^2 := by
    unfold R Late77.num
    rw [N_eq]
    field_simp [Chart.m_pos.ne']
  obtain ⟨hl,hr⟩ := distances hk
  rw [h₁,divided,affine,K_split]
  field_simp [Quartic77.Fixed.Dyadic.Contact.a_pos.ne']
  ring

end
end Low77.Fractions

/-!
# Exact primitive of the cut density

Logarithms of small distances to the ellipse are eliminated by the
height identity, before any numerical bounds are applied.
-/
namespace Low77.Fractions
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {t F : ℝ}

theorem root_dist (hq : 0 < Q t) : 0 < root+t ∧ 0 < root-t := by
  rw [Qpoly,← root_sq] at hq
  constructor <;> nlinarith only [hq,root_pos]

private theorem log_der (hq : 0 < Q t) :
    HasDerivAt (fun x => Real.log (root+x)-Real.log (root-x)) (2*root/Q t) t := by
  obtain ⟨hl,hr⟩ := root_dist hq
  have h := hasDerivAt_id' t
  apply (((h.const_add root).log hl.ne').sub ((h.const_sub root).log hr.ne')).congr_deriv
  field_simp
  rw [Qpoly,← root_sq]
  ring

private theorem reg_der (hq : 0 < Q t) :
    HasDerivAt regular ((S t-(Data.g:ℝ)*Chart.m*Q' t)/Q t^2) t := by
  have h := (hasDerivAt_const_mul l0 (x:=t)).add_const l1
  have h₂ := (hasDerivAt_const_mul y4 (x:=t)).add (h.div (qd t) hq.ne')
  have h₃ := h₂.add (((qd t).log hq.ne').const_mul l2)
  apply (h₃.add ((log_der hq).const_mul l3)).congr_deriv
  unfold S l0 l1 l2 l3 d0 d2
  field_simp [root_pos.ne',Z0p.ne']
  rw [Qpoly,Q']
  ring

theorem primitive_der (hq : 0 < Q t) (hk : 0 < K t) : HasDerivAt primitive (R t) t := by
  obtain ⟨hl,hr⟩ := distances hk
  have h := hasDerivAt_id' t
  have h₁ := ((h.sub_const (epX false)).log hl.ne').const_mul sl
  have h₂ := ((h.const_sub (epX true)).log hr.ne').const_mul sr
  apply (((reg_der hq).add h₁).add h₂).congr_deriv
  rw [R_split hq hk]
  ring

theorem integral (hf : Good F) : diff cut F = diff primitive F := by
  rw [← hf.cut_diff]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ h => primitive_der (hf.wall_pos h).1 (hf.wall_pos h).2) hf.R_int

def cross (F : ℝ) := Quartic77.Fixed.Dyadic.Contact.a*(x true F-epX false)*(epX true-x false F)
def offset (F : ℝ) := diff regular F - (sr-sl)*Real.log (cross F) -
  Chart.m*(sr*Real.log (Q (x true F))-sl*Real.log (Q (x false F)))
def alpha := Chart.m*(sr-sl)

private theorem logs (hf : Good F) (j : Bool) :
    Chart.m*(F-Real.log (Q (x j F))) = Real.log Quartic77.Fixed.Dyadic.Contact.a +
      Real.log (x j F-epX false) + Real.log (epX true-x j F) := by
  obtain ⟨hl,hr⟩ := distances (hf.pos j).2
  have he : Real.log (Q (x j F))+Real.log (K (x j F))/Chart.m = F := hf.height j
  rw [K_split,Real.log_mul (mul_ne_zero Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl.ne') hr.ne',
    Real.log_mul Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl.ne'] at he
  field_simp [Chart.m_pos.ne'] at he
  linarith only [he]

theorem cut_eq (hf : Good F) : diff cut F = alpha*F + offset F := by
  obtain ⟨hl,_⟩ := distances (hf.pos true).2
  obtain ⟨_,hr⟩ := distances (hf.pos false).2
  rw [integral hf]
  unfold alpha offset diff primitive cross
  rw [Real.log_mul (mul_ne_zero Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl.ne') hr.ne',
    Real.log_mul Quartic77.Fixed.Dyadic.Contact.a_pos.ne' hl.ne']
  linear_combination sl*(logs hf false)-sr*(logs hf true)


end
end Low77.Fractions
