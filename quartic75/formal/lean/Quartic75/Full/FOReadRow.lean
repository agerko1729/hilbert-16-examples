import Lean

/-!
# Literal integer coefficient lists

An even literal encodes half its value. An odd literal encodes minus
half its successor. The elaborator produces ordinary list and integer
constructors. All bounds on the resulting data require separate proofs.
-/
namespace Full75
open Lean

elab "full_row%[" xs:num,* "]" : term => do
  let int := mkConst ``Int
  let cons := mkApp (mkConst ``List.cons [.zero]) int
  let mut row := mkApp (mkConst ``List.nil [.zero]) int
  for a in xs.getElems.reverse do
    let n := a.getNat
    let sign := if n % 2 == 0 then ``Int.ofNat else ``Int.negSucc
    let x := mkApp (mkConst sign) (mkRawNatLit (n/2))
    row := mkApp2 cons x row
  return row

end Full75
