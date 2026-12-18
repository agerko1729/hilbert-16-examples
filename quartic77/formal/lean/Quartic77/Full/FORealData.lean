import Quartic77.Full.FOForm

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal
def H (w : ℝ) := 4*a^2*w
def lam (t w : ℝ) := rat.lam t (H w)
def amp (t w : ℝ) := Full77.A t (H w)
def dom := Icc (1/10^7:ℝ) 1
def wide := Icc (0:ℝ) 1
def span := Icc (-1:ℝ) 1
def tol : ℝ := 1/10^560

/-- The normalized pole parameters are polynomials in the level w. -/
structure Label where
  b : ℝ → ℝ
  V : ℝ → ℝ
  ρ : ℝ → ℝ
  β : ℝ → ℝ

/-- The first argument of the proposal is the local panel coordinate. -/
structure Box where
  lo : ℝ
  hi : ℝ
  lam : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  F : ℝ → ℝ → ℝ

def Box.i (P : Box) := (P.hi-P.lo)/2
def Box.t (P : Box) (j : ℝ) := (P.lo+P.hi)/2+P.i*j

/-- Field coefficients and the two components of the initial ray. -/
structure Coeff (α : Type) where
  m : α
  nu : α
  scale : α
  p : α
  q : α
  c : α
  e : α
  d : α
  U0 : α
  W0 : α
  gamma : α
  g : α
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  t0 : α
  t1 : α
  t3 : α
  t5 : α
  uU : α
  uW : α
  r0 : α
  r1 : α
  r2 : α
  s0 : α
  s1 : α
  s2 : α

def coeff : Coeff ℝ :=
  ⟨Chart.m,Chart.m⁻¹,4*a^2,p,q,c,e,d,U0,W0,gamma,Data.g,
   Data.a0,Data.a1,Data.a2,Data.a3,Data.a4,Data.a5,Data.t0,Data.t1,Data.t3,Data.t5,
   Data.uU,Data.uW,Data.r0,Data.r1,Data.r2,Data.s0,Data.s1,Data.s2⟩

namespace Coeff
variable {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 5]
variable (k : Coeff α)
def sq (x : α) := x*x
def B1 (t : α) := k.U0*(1-sq t)-2*k.W0*t
def B2 (t : α) := k.W0*(1-sq t)+2*k.U0*t
def B1d (t i : α) := (k.U0*t+k.W0)*(0-2*i)
def B2d (t i : α) := (k.U0-k.W0*t)*(2*i)
def J (t : α) := sq (k.B1 t)+sq (k.B2 t)
def L (t : α) := k.p*sq (k.B1 t)+k.q*sq (k.B2 t)
def Jd (t i : α) := 2*(k.B1 t*k.B1d t i+k.B2 t*k.B2d t i)
def Ld (t i : α) := 2*(k.p*k.B1 t*k.B1d t i+k.q*k.B2 t*k.B2d t i)
def Q (t v : α) := 1-sq v*k.J t
def K (t v : α) := 1-sq v*k.L t
def den (t v : α) := k.m*k.J t*k.K t v+k.L t*k.Q t v
def U (t v : α) := v*k.B1 t
def W (t v : α) := v*k.B2 t
def X (t v : α) := k.c*k.U t v+k.e*k.W t v
def Y (t v : α) := k.c*k.W t v-k.e*k.U t v
def Ud (t i v vd : α) := vd*k.B1 t+v*k.B1d t i
def Wd (t i v vd : α) := vd*k.B2 t+v*k.B2d t i
def Yd (t i v vd : α) := k.c*k.Wd t i v vd-k.e*k.Ud t i v vd
def shift (t v : α) := k.uU*k.U t v+k.uW*k.W t v
def os (t v : α) := k.Q t v*(k.a2*k.W t v-k.a5*k.U t v)
def ou (t v : α) := k.os t v*k.U t v-(k.a3+k.a4*k.Q t v+k.a5*sq (k.Q t v))
def ow (t v : α) := k.os t v*k.W t v+(k.a0+k.a1*k.Q t v+k.a2*sq (k.Q t v))
def curl (t v : α) :=
  let Q := k.Q t v
  let K := k.K t v
  let U := k.U t v
  let W := k.W t v
  2*U*(K+k.p*Q)*k.ow t v-2*W*(K+k.q*Q)*k.ou t v -
    Q*K*(U*(2*k.a1+5*k.a2*Q)+W*(2*k.a4+5*k.a5*Q))
def n0 (t i v vd : α) := k.ou t v*k.Ud t i v vd+k.ow t v*k.Wd t i v vd
def omega (t i v vd : α) :=
  k.W t v*(k.r0+k.r1*k.Q t v+k.r2*k.K t v)*k.Ud t i v vd +
  k.U t v*(k.s0+k.s1*k.Q t v+k.s2*k.K t v)*k.Wd t i v vd
def todd (t v : α) :=
  let x := k.X t v
  x*(k.t1+sq x*(k.t3+k.t5*sq x))
def D (t v : α) := sq k.d - sq (k.Y t v)
def D1 (t w β ρ : α) := sq (t-β)+w*sq ρ
def D2 (t w β ρ : α) := sq (1+β*t)+w*sq ρ*sq t
def turn (t i v vd : α) :=
  2*k.den t v*vd+v*(k.m*k.Jd t i*k.K t v+k.Ld t i*k.Q t v)
def anchor (t v vw : α) := 2*v*k.den t v*vw+k.scale*k.m*k.Q t v*k.K t v
def gauge (t i v Ad : α) :=
  2*k.Q t v*k.K t v*k.den t v*Ad-k.m*(k.B1 t*k.B2d t i-k.B2 t*k.B1d t i)*k.curl t v
def pole (t v A b : α) :=
  k.d*(k.todd t v-k.Q t v*k.K t v*A) -
  k.Y t v*(k.t0+k.g*k.m*k.K t v - k.Q t v*k.K t v*b)
def common (t i v vd A Ad : α) :=
  k.K t v*k.omega t i v vd+(k.gamma*A*k.K t v-k.shift t v)*k.n0 t i v vd +
  k.Q t v*k.K t v*k.shift t v*Ad*k.nu
def score (t i v vd A Ad b w V ρ β Fd : α) :=
  let Q := k.Q t v
  let K := k.K t v
  let d := k.D t v
  let p := D1 t w β ρ
  let q := D2 t w β ρ
  Q*sq K*d*(p*q*Fd+i*w*V*ρ*(p+q)) -
    (2*d*k.common t i v vd A Ad + 2*K*k.Yd t i v vd*k.pole t v A b)*p*q

end Coeff
end CertReal

end
end Full77
