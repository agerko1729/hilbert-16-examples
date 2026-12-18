import Quartic77.Full.FOData

/-! # Pullback of the full-oval form and its periodic gauge -/
namespace Full77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

def step (b : Bool) := if b then eps else 0
def part (i : Bool) (f : ℝ → ℝ → ℝ) := if i then d2 f else d1 f

def ou (u w : ℝ) := Aux.Q u w*((Data.a2:ℝ)*w-(Data.a5:ℝ)*u)*u-Aux.A2 (Aux.Q u w)
def ow (u w : ℝ) := Aux.Q u w*((Data.a2:ℝ)*w-(Data.a5:ℝ)*u)*w+Aux.A1 (Aux.Q u w)
def curl (u w : ℝ) :=
  let z := Aux.Q u w
  let k := Aux.K u w
  2*u*(k+p*z)*ow u w-2*w*(k+q*z)*ou u w -
    z*k*(u*(2*(Data.a1:ℝ)+5*(Data.a2:ℝ)*z)+w*(2*(Data.a4:ℝ)+5*(Data.a5:ℝ)*z))

def prim (f : ℝ → ℝ → ℝ) (t h : ℝ) := -(∫ s in t..t+Real.pi, f s h)/2

namespace Rays
variable (r : Rays)
def du (i : Bool) := part i r.U
def dw (i : Bool) := part i r.W
def dx (i : Bool) (t h : ℝ) := c*r.du i t h+e*r.dw i t h
def dy (i : Bool) (t h : ℝ) := -e*r.du i t h+c*r.dw i t h
def dq (i : Bool) (t h : ℝ) := Aux.dQ (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h)
def dk (i : Bool) (t h : ℝ) := Aux.dK (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h)
def ab (t h : ℝ) := r.Q t h*r.K t h
def ell (i : Bool) (t h : ℝ) := r.dy i t h / Aux.L (r.y t h)
def shift (t h : ℝ) := Aux.shift (r.U t h) (r.W t h) / r.K t h
def ds (i : Bool) (t h : ℝ) :=
  (Aux.shift (r.du i t h) (r.dw i t h) - r.shift t h*r.dk i t h)/r.K t h
def ev (t h : ℝ) := -(Data.g:ℝ)*Chart.m/r.Q t h
def n (i : Bool) (t h : ℝ) :=
  (ou (r.U t h) (r.W t h)*r.du i t h+ow (r.U t h) (r.W t h)*r.dw i t h)/r.ab t h
def mu (i : Bool) (t h : ℝ) := r.n i t h-(Data.g:ℝ)*r.dk i t h/r.ab t h
def corr (i : Bool) (t h : ℝ) := Aux.correction (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h)/r.ab t h
def det (t : ℝ) := r.B₁ t*deriv r.B₂ t-r.B₂ t*deriv r.B₁ t
def cur (t h : ℝ) := Chart.m*r.det t*curl (r.U t h) (r.W t h)/(2*r.ab t h*r.den t h)
def te (t h : ℝ) := (Data.t0:ℝ)/r.ab t h-r.ev t h
def tor (t h : ℝ) := (Aux.T (r.x t h)-(Data.t0:ℝ))/r.ab t h
def common (t h v : ℝ) := 2*(r.corr false t h+
  (gamma*v-r.shift t h)*r.n false t h+r.shift t h*r.cur t h/Chart.m)
def pair (t h v : ℝ) := r.common t h v +
  (r.te t h+r.tor t h-v)*r.dy false t h/(d+r.y t h) -
  (r.te t h-r.tor t h+v)*r.dy false t h/(d-r.y t h)
end Rays

def odd := prim ang.cur
def gauge (t h : ℝ) := odd t h+ang.ev t h
def I (t h : ℝ) := prim (ang.n false) t h+ang.ev t h
def E (t h : ℝ) :=
  h+Real.log (1+eps*ang.shift t h)/Chart.m+eps*Real.log (Aux.L (y t h))-sigma*I t h

def factor (b : Bool) (t h : ℝ) := 1+step b*ang.shift t h
def move (i b : Bool) (t h : ℝ) := ang.ell i t h+ang.ds i t h/(Chart.m*factor b t h)
def extra (i b : Bool) (t h : ℝ) :=
  (ang.corr i t h+(Aux.b (x t h)*ang.dx i t h+Aux.T (x t h)*ang.ell i t h)/ang.ab t h-
    ang.shift t h*ang.mu i t h)/factor b t h
def drive (i b : Bool) (t h : ℝ) :=
  gamma*(ang.mu i t h+step b*extra i b t h)-move i b t h
def denom (b : Bool) (t h : ℝ) := 1-step b*drive true b t h
def D (b : Bool) (t h : ℝ) := drive false b t h/denom b t h
def F (b : Bool) (t h : ℝ) := extra false b t h+(gauge t h+step b*extra true b t h)*D b t h

def A (t h : ℝ) := odd (phase t) h
def density (t h : ℝ) := rat.pair t h (A t h)
def period (h : ℝ) := ∫ t in (-1:ℝ)..1, density t h

end
end Full77
