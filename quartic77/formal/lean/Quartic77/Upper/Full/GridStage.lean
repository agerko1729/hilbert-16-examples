import Quartic77.Upper.Full.GridFast
import Quartic77.Upper.Full.ScaledRow

/-! The five largest input polynomials can be checked in separate
kernel calculations before testing their products. -/
namespace Whole77.Broad
open Bivariate
open Full77.Level (Rows dx)
set_option autoImplicit false
def codeAgrees {l : Layout} (a b : Grid l) :=
  a.code=b.code ∧ a.len=b.len ∧ a.mass=b.mass ∧ a.err=b.err
  deriving Decidable
theorem eqCode {l : Layout} {a b : Grid l} (h : codeAgrees a b) : a=b := by
  cases a;cases b
  simp only [codeAgrees] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

variable (u : Run) (s : Slab) (p : Panel)
abbrev Run.read (u : Run) : Rows → Grid u.layout := readFast u.layout u.level
variable (v vd a ad z : Grid u.layout)
def Run.data : Point (Grid u.layout) :=
  let M := (fastSee u.layout u.level).point s p
  let d := Grid.rat u.layout (1/p.scale)
  { M with v:=v,vd:=d*vd,A:=a,Ad:=d*ad,Hd:=d*z }
def Run.pass (o : Op) : Prop :=
  u.layout.bits ≤ 2240 ∧ 0 < u.den ∧ ((u.data s p v vd a ad z).act o).check u.precision u.den
  deriving Decidable
def Run.passed : Prop :=
  u.pass s p v vd a ad z .turn ∧ u.pass s p v vd a ad z .guide ∧ u.pass s p v vd a ad z .score
  deriving Decidable
variable {u s p v vd a ad z}
theorem Run.fromStages (h0 : codeAgrees (u.read p.v) v) (h1 : codeAgrees (u.read (dx p.v)) vd)
    (h2 : codeAgrees (u.read p.a) a) (h3 : codeAgrees (u.read (dx p.a)) ad)
    (h4 : codeAgrees (u.read (dx p.z)) z) (ok : u.passed s p v vd a ad z) : u.ok s p := by
  rw [←eqCode h0,←eqCode h1,←eqCode h2,←eqCode h3,←eqCode h4] at ok
  exact ok

/-! Read a literal input, propose the packed integer and its bounds.
The proposal, including its length and rounding error, is verified by
`codeAgrees` before it contributes to a theorem. -/
open Lean
private def intExpr : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
private def readInt : Expr → Option Int
  | .app (.const n _) (.lit (.natVal i)) =>
    if n == ``Int.ofNat then some (.ofNat i)
    else if n == ``Int.negSucc then some (.negSucc i)
    else none
  | _ => none
private def readList {α : Type} (f : Expr → Option α) : Nat → Expr → Option (List α)
  | 0, _ => none
  | _+1, .app (.const n _) _ => if n == ``List.nil then some [] else none
  | k+1, .app (.app (.app (.const n _) _) a) b =>
    if n == ``List.cons then do
      return (←f a) :: (←readList f k b)
    else none
  | k+1, .mdata _ a => readList f k a
  | k+1, .letE _ _ v body _ => readList f k (body.instantiate1 v)
  | _+1, _ => none
elab "packed_arc%[" deg:num "," weight:num "," bits:num "," room:num "," cap:num "," order:num "|" diff:num "|" p:ident "]" : term => do
  let l : Layout := ⟨deg.getNat,weight.getNat,bits.getNat,room.getNat,cap.getNat⟩
  let val ← Elab.Term.elabTerm p none
  let some n := val.constName? | throwError "expected a polynomial name"
  let some value := (←getConstInfo n).value? | throwError "expected polynomial data"
  let some array := readList (readList readInt 4096) 4096 value | throwError "expected nested integer lists"
  let data := if diff.getNat == 0 then array else dx array
  let pack := readFast l order.getNat data
  let layout := mkAppN (mkConst ``Layout.mk)
    (#[l.degree,l.weight,l.bits,l.room,l.cap].map mkRawNatLit)
  return mkAppN (mkConst ``Grid.mk)
    #[layout,intExpr pack.code,mkRawNatLit pack.len,intExpr pack.mass,intExpr pack.err]
/-! If the shift used in the packed representation is much smaller
than the common exponent, preserve distinct hashes there too. -/
elab "oval_dense%[" h:num "|" k:num "|" xs:num,* "]" : term => do
  let cons := mkApp (mkConst ``List.cons [.zero]) (mkConst ``Int)
  let mut row := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Int)
  let mut even : Int := 0
  let mut odd : Int := 0
  let mut i := xs.getElems.size
  for a in xs.getElems.reverse do
    i := i - 1
    let n := a.getNat
    let low : Int := if i == 0 then 0 else if i == 2 then -even else if i == 1 then -odd
      else (n % 4294967291 : Nat)
    if i % 2 == 0 then even := even + low else odd := odd + low
    let code : Int := if n % 2 == 0 then ((n/2) <<< k.getNat : Nat)
      else -(Int.ofNat (((n+1)/2) <<< k.getNat))
    row := mkApp2 cons (intExpr (code + low + (low <<< h.getNat))) row
  return row
end Whole77.Broad
