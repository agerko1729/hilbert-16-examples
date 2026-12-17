import Quartic75.Late.LLPanelBase
import Quartic75.Late.LLTurn
import Quartic75.Center.WCPacked

/-! # Dyadic model of a panel in the signed square-root coordinate -/
namespace LateChord.Cert
open MidChord.Poly
open MidChord.Poly.Model hiding p
open MidChord.Check (one two sq hpoly)
open MidChord.Input (p q m a0 a1 a2 a3 a4 a5)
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
def level (r0 : ℤ) := literal r0 * (one-sq s.arg)

def ode :=
  (one-sq s.arg) * exactP (diff s.j) + two*m*s.jac*s.arg*exactP s.j

def vres (r0 : ℤ) :=
  let v := exactP s.v
  let u := sq s.arg
  fast (exactP s.j) ((q-p)*u*(fast v v) - q*literal r0*u + tauM r0) - tauM r0

def wres (r0 : ℤ) :=
  let w := exactP s.w
  fast (exactP s.j) ((q-p)*(fast w w) - one + p - p*s.level r0) + tauM r0

def terms (r0 : ℤ) (sym : Bool) :=
  let z := s.level r0
  let v := hpoly a3 a4 a5 z * sq s.arg * exactP s.v
  if sym then two*v else v + hpoly a0 a1 a2 z * s.arg * exactP s.w

def density (r0 : ℤ) (sym : Bool) :=
  sq (s.level r0) * exactP (diff s.prim) -
    fast (s.jac*two*literal r0*exactP s.j) (s.terms r0 sym)

end ArcData
end LateChord.Cert
