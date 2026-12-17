import Quartic77.Full.FOPackTrim
import Quartic75.Center.WCPackedBase

/-!
# Enclosures for polynomials stored by Kronecker substitution

The scale of a coefficient and the base for packing are different.
The model tracks an upper bound on the polynomial's length and
coefficient norm and an absolute error at the evaluation point.
Every arithmetic operation is conservative even when a proposed
packing or degree bound is unsuitable.
-/
namespace Low77.Packed
open Full77
open MidChord.Poly
set_option autoImplicit false

def bits := 230
def slots := 552
def cap := 64
def S := Pack.unit bits
def B := Pack.unit slots

structure Model where
  code : ℤ
  len : ℕ
  mass : ℤ
  err : ℤ

namespace Model

def size (a : Model) := a.mass+a.err
def literal (v e : ℤ) : Model := ⟨v,1,|v|,e⟩
def const (v : ℤ) := literal (S*v) 0
def var : Model := ⟨B*S,2,S,0⟩
def upper (v : ℤ) := v/S+1

def trim (v : Model) :=
  if v.len > cap ∧ 4*v.mass < B ∧ 2 * |v.code| ≤ Pack.unit (slots*cap) then
    {v with len := cap}
  else v

def plus (u v : Model) : Model :=
  ⟨u.code+v.code, max u.len v.len, u.mass+v.mass, u.err+v.err⟩
def neg (u : Model) : Model := { u with code := -u.code }
def product (u v : Model) : Model :=
  let n := u.len+v.len
  let w := u.mass*v.mass
  if 4*w < B then
    trim ⟨Pack.round slots bits n (u.code*v.code),n,upper w+n,upper (u.err*v.size+u.mass*v.err)+n⟩
  else literal 0 (upper (u.size*v.size))

instance : Add Model := ⟨plus⟩
instance : Neg Model := ⟨neg⟩
instance : Sub Model := ⟨fun u v => u + -v⟩
instance : Mul Model := ⟨product⟩
instance (n : ℕ) : OfNat Model n := ⟨const n⟩

def check (a : Model) : Prop :=
  4*a.mass < B ∧ ((a.len:ℤ)*Pack.unit 70+a.err)*10^43 ≤ S ∧
  Pack.round slots 70 a.len a.code=0
  deriving Decidable

noncomputable section

structure Rep (t : ℝ) (a : Model) (y : ℝ) (p : P) : Prop where
  code : atZ p B = a.code
  len : p.length ≤ a.len
  mass : wt p ≤ a.mass
  err : |(S:ℝ)*y-ev p t| ≤ a.err

def Fits (t : ℝ) (a : Model) (y : ℝ) := ∃ p,Rep t a y p
end
end Model
end Low77.Packed
