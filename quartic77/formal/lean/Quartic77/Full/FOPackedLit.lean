import Quartic77.Full.FOPackedInput
import Lean

/-!
# Proposing cached integers from an existing coefficient list

The elaborator only returns a literal list of integers and two natural
numbers. A kernel reduction must separately check its numerical content
against Cache.make on the original table.
-/
namespace Full77.Packed
open Lean Meta Elab Term
set_option autoImplicit false

private def mkZ : Int → Expr
  | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

private def mkVec (p : List Int) : Expr :=
  let ty := Lean.mkConst ``Int
  let cons := mkApp (Lean.mkConst ``List.cons [.zero]) ty
  p.foldr (fun x r => mkApp2 cons (mkZ x) r) (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

private def readZ (u : Expr) : MetaM Int := do
  let v ← whnf u
  let n ← whnf v.appArg!
  if let .lit (.natVal k) := n then
    if v.isAppOfArity ``Int.ofNat 1 then return Int.ofNat k
    if v.isAppOfArity ``Int.negSucc 1 then return Int.negSucc k
  throwError "Expected a literal integer coefficient"

private def readVec {α : Type} (f : Expr → MetaM α) (p : Expr) : MetaM (List α) := do
  let mut cur := p
  let mut out := []
  for _ in [:16384] do
    let v ← whnf cur
    if v.isAppOfArity ``List.nil 1 then return out.reverse
    unless v.isAppOfArity ``List.cons 3 do
      throwError "Expected a literal coefficient list"
    out := (← f v.appFn!.appArg!) :: out
    cur := v.appArg!
  throwError "Coefficient list is too long"

private def mkCache (cache : Cache) : Expr :=
  mkApp4 (Lean.mkConst ``Cache.mk) (mkVec cache.code) (mkVec cache.mass)
    (mkRawNatLit cache.len) (mkRawNatLit cache.tailLen)

elab "cache_rows% " p:term:max : term => do
  let x ← elabTerm p (some (Lean.mkConst ``Full77.Level.Rows))
  let rows ← readVec (readVec readZ) x
  return mkCache (Cache.make rows)

elab "cache_dx% " p:term:max : term => do
  let x ← elabTerm p (some (Lean.mkConst ``Full77.Level.Rows))
  let rows ← readVec (readVec readZ) x
  return mkCache (Cache.make (Full77.Level.dx rows))

end Full77.Packed
