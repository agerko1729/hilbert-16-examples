import Lean

/-! Positive and negative integer rows with a common binary shift.
The elaborator constructs literals and list constructors. -/
namespace Whole77
open Lean

elab "oval_row%[" k:num "|" xs:num,* "]" : term => do
  let int := mkConst ``Int
  let cons := mkApp (mkConst ``List.cons [.zero]) int
  let mut row := mkApp (mkConst ``List.nil [.zero]) int
  for a in xs.getElems.reverse do
    let n := a.getNat
    let x := if n % 2 == 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit ((n/2) <<< k.getNat))
      else mkApp (mkConst ``Int.negSucc) (mkRawNatLit ((((n+1)/2) <<< k.getNat)-1))
    row := mkApp2 cons x row
  return row
/-! The arc data keep small integers in the low bits so that integer
literals have distinct hashes. The correction vanishes at 0 and ±1.
All bounds are checked on the resulting lists themselves. -/
elab "oval_arc%[" k:num "|" xs:num,* "]" : term => do
  let int := mkConst ``Int
  let cons := mkApp (mkConst ``List.cons [.zero]) int
  let mut row := mkApp (mkConst ``List.nil [.zero]) int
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
    let x := match code + low with
      | .ofNat a => mkApp (mkConst ``Int.ofNat) (mkRawNatLit a)
      | .negSucc a => mkApp (mkConst ``Int.negSucc) (mkRawNatLit a)
    row := mkApp2 cons x row
  return row
end Whole77
