import Quartic75.Exterior.PEInput

/-! # Polynomial residual models for the seven early-peak integrals -/
namespace PeakEarly.Cert
open MidChord.Poly MidChord.Poly.Model
open MidChord.Check (one two sq hpoly)
open Verify (Kind)
set_option autoImplicit false

structure Arc where
  a : ℤ
  b : ℤ
  ji : ℤ
  jf : ℤ
  j : P
  f : P
  g : P
  e : P
  v : P
  u : P
  w : P

namespace Arc
variable (x : Arc) (k : Kind) (s : Limits)

def arg := WideChord.Check.affine (.dy x.a) (.dy x.b)
def dx := WideChord.Check.width (.dy x.a) (.dy x.b)
def gap := s.hi-s.lo
def width := x.dx*gap s
def line := s.lo+gap s*x.arg
def z := match k with
  | .low => s.lo+gap s*sq x.arg
  | .top | .wall => one
  | _ => x.line s
def dz := match k with
  | .low => two*gap s*x.arg
  | .top | .wall => unit 0
  | _ => gap s
def exponent := match k with
  | .low | .patch => MidChord.Input.m
  | _ => -MidChord.Input.m

def ode := x.z k s*exactP (diff x.j) + (exponent k*x.dz k s*x.dx)*exactP x.j
def deltaM := MidChord.Input.q-MidChord.Input.p
def e0 (z : Model) := MidChord.Input.q*(one-z)-one
def w0 (z : Model) := one-MidChord.Input.p+MidChord.Input.p*z
def hU := hpoly MidChord.Input.a3 MidChord.Input.a4 MidChord.Input.a5
def hW := hpoly MidChord.Input.a0 MidChord.Input.a1 MidChord.Input.a2

def square (v : P) := fast (exactP v) (exactP v)
def er (z : Model) (v : P) := deltaM*square v-e0 z
def wr (z : Model) (v : P) := deltaM*square v-w0 z

def turnU :=
  deltaM*sq x.arg*square x.u-e0 (x.z .low s)+exactP x.j

def turnF :=
  let z := x.z .low s
  fast (sq z*exactP x.j) (exactP (diff x.f)) - unit 4*x.width s*sq x.arg*exactP x.u*hU z

def ellipseP (jump : Bool) :=
  let z := x.line s
  let a := hU z*exactP x.e
  let b := hW z*exactP x.v
  if jump then a-b else a+b

def ellipseF (jump : Bool) := sq (x.line s)*exactP (diff x.f) +
  fast (x.width s*exactP x.j) (x.ellipseP s jump)

def patchF :=
  let z := x.line s
  fast (deltaM*sq z*(exactP x.e+exactP x.u)) (exactP (diff x.f)) - x.width s*hU z

def patchG :=
  let z := x.line s
  fast (deltaM*sq z*(exactP x.v+exactP x.w)) (exactP (diff x.g)) - x.width s*hW z

def topZ := bigAM-deltaM*sq (s.hi*x.arg)*qInvM
def topF := MidChord.Input.q*sq (x.topZ s)*exactP (diff x.f) + two*x.width s*hU (x.topZ s)
def wallF := DregM (x.line s)*exactP (diff x.f)-x.width s*NregM (x.line s)

def integral := if k = .patch then WideChord.Check.integral x.g-WideChord.Check.integral x.f
  else WideChord.Check.integral x.f

end Arc
end PeakEarly.Cert
