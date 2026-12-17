import Quartic75.Exterior.PKPanelBase
import Quartic75.Exterior.PKTurn
import Quartic75.Center.WCPacked

/-! # Dyadic model of a panel in the cubic coordinate -/
namespace PKChord.Cert
open MidChord.Poly
open MidChord.Poly.Model hiding p
open MidChord.Check (one two sq hpoly)
open MidChord.Input (m a0 a1 a2 a3 a4 a5)
set_option autoImplicit false

structure ArcData where
  a : ℤ
  b : ℤ
  ji : ℤ
  jf : ℤ
  j : P
  v : P
  w : P
  prim : P

namespace ArcData
variable (s : ArcData)
def arg := WideChord.Check.affine (.dy s.a) (.dy s.b)
def jac := WideChord.Check.width (.dy s.a) (.dy s.b)
def three := two+one
def six := two*three
def gap (r0 u0 : ℤ) := literal r0 - literal u0
def roll := s.arg*(one-s.arg)
def level (r0 u0 : ℤ) := literal r0 - gap r0 u0*(sq s.arg*(three - two*s.arg))

def ode (r0 u0 : ℤ) :=
  s.level r0 u0 * exactP (diff s.j) + six*m*s.jac*gap r0 u0*s.roll*exactP s.j

def vres (r0 u0 : ℤ) :=
  let v := exactP s.v
  let q := MidChord.Input.q
  let p := MidChord.Input.p
  fast (exactP s.j) ((q-p)*sq s.roll*(fast v v) - q*(one-s.level r0 u0) + one) + tauM r0

def wres (r0 u0 : ℤ) :=
  let w := exactP s.w
  let q := MidChord.Input.q
  let p := MidChord.Input.p
  fast (exactP s.j) ((q-p)*(fast w w) - one + p - p*s.level r0 u0) - tauM r0

def terms (r0 u0 : ℤ) (sym : Bool) :=
  let z := s.level r0 u0
  let v := hpoly a3 a4 a5 z * (s.roll * exactP s.v)
  if sym then two*v else v + hpoly a0 a1 a2 z * exactP s.w

def density (r0 u0 : ℤ) (sym : Bool) :=
  sq (s.level r0 u0) * exactP (diff s.prim) -
    fast (six*s.jac*gap r0 u0*s.roll*exactP s.j) (s.terms r0 u0 sym)

end ArcData
end PKChord.Cert
