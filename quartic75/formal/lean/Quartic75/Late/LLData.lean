import Quartic75.Center.CCNominalContacts

/-! # Parametrization by the value of K at the turn U = 0 -/
namespace LateChord
noncomputable section
open Quartic75 Dyadic
open Dyadic.ChordForm (wallU wallW H₁ H₂ delta)
set_option autoImplicit false

abbrev Q := Contact.Q
abbrev K := Contact.K

def tau (l : ℝ) := Real.exp l
def r (l : ℝ) := ((Data.q:ℝ)-1+tau l)/(Data.q:ℝ)
def h (l : ℝ) := Chart.T-(Real.log (r l)+l/Chart.m)
def x (i : Bool) (l : ℝ) := if i then (Center75.Nominal.ends (h l)).2
  else (Center75.Nominal.ends (h l)).1
def y (i : Bool) (l : ℝ) := Real.sqrt (1-Q (x i l)/r l)

structure Good (l : ℝ) : Prop where
  contacts : Center75.Nominal.Contacts (h l) (x false l) (x true l)
  left : -117/1000 < x false l ∧ x false l < -105/1000
  right : 12/100 < x true l ∧ x true l < 321/1000
  rightK : 4/10 < K (x true l) ∧ K (x true l) < 655/1000
  scale : tau l < 3/100
  turn : 92/100 < r l ∧ r l < 93/100
  lower : 2/1000 < y false l
  order : y false l < y true l
  upper : y true l < 32/100

def J (s : ℝ) := Real.exp (Chart.m*Real.log (1-s^2))
def z (l s : ℝ) := r l*(1-s^2)
def k (l s : ℝ) := tau l/J s
def sec (s : ℝ) := if s = 0 then Chart.m else (1/J s-1)/s^2
def V (l s : ℝ) := Real.sqrt (((Data.q:ℝ)*r l+tau l*sec s)/delta)
def D (l s : ℝ) := Real.sqrt ((1-(Data.p:ℝ)+(Data.p:ℝ)*z l s-k l s)/delta)
def U (l s : ℝ) := s*V l s
def W (l s : ℝ) := -D l s
def F (l s : ℝ) :=
  2*r l*s*J s*(H₂ (z l s)*U l s-H₁ (z l s)*W l s)/(z l s)^2
def arc (l : ℝ) := ∫ s in -(y false l)..y true l, F l s

structure Inside (l s : ℝ) : Prop where
  turn : 92/100 < r l ∧ r l < 93/100
  scale : tau l < 3/100
  range : |s| < 32/100
  kval : k l s < 66/100

def Q' (t : ℝ) := -2*t
def K' (t : ℝ) := 2*(Contact.b-Contact.a*t)
def T' (t : ℝ) := (Data.t1:ℝ) + 3*(Data.t3:ℝ)*t^2 + 5*(Data.t5:ℝ)*t^4
def omega (t : ℝ) := Aux.omega (wallU t) (wallW t) Data.c Data.e
def B (t : ℝ) := (Chart.m*ChordForm.E (Q t) (wallU t) (wallW t)-Aux.T t)/(Chart.m*Q t)
def num (t : ℝ) :=
  (Chart.m*omega t-T' t)*Q t - (Chart.m-1)*Aux.T t*Q' t - Chart.m^2*Data.g*Q' t*K t
def R (t : ℝ) := num t/(Chart.m*Q t^2*K t)
def corrected (c t : ℝ) := R t - c*(K' t/K t+Chart.m*Q' t/Q t)
def wall (l : ℝ) :=
  tau l*(∫ t in x false l..x true l, R t) + J (y false l)*B (x false l)-J (y true l)*B (x true l)
def N (l : ℝ) := tau l*Center75.Nominal.test (h l)

theorem tau_pos (l : ℝ) : 0 < tau l := Real.exp_pos _
theorem J_pos (s : ℝ) : 0 < J s := Real.exp_pos _
theorem qr (l : ℝ) : (Data.q:ℝ)*r l = (Data.q:ℝ)-1+tau l :=
  mul_div_cancel₀ _ (by linarith only [Chart.q_bounds.1])

end
end LateChord
