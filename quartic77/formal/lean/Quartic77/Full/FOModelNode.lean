import Quartic77.Full.FOFieldData
import Quartic77.Full.FOPackTree
import Quartic77.Full.FOTable

/-! # Integer models for the residuals at a sampled height -/
namespace Full77.Table
open Packed
set_option autoImplicit false

def mark (j : ℤ) := Model.literal (Pack.unit 2232*j) 0
def atZero (p : Level.Rows) (k : ℤ) := Model.literal (MidChord.Poly.atZ (Level.atT p 0) k) 0

namespace Box
variable (T : Box)
def i := mark (T.hi-T.lo)
def t := mark (T.lo+T.hi)+T.i*Model.var
def turn (k : ℤ) := field.turn T.t T.i (fastNode T.L k) (fastNode (Level.dx T.L) k)
def anchor (k : ℤ) := field.anchor (mark (T.lo+T.hi)) (atZero T.L k)
  (Model.literal (MidChord.Poly.atZ (MidChord.Poly.diff (Level.atT T.L 0)) k) 0)
def gauge (k : ℤ) := field.gauge T.t T.i (fastNode T.L k) (fastNode (Level.dx T.A) k)
def score (P : Label) (k : ℤ) :=
  field.score T.t T.i (fastNode T.L k) (fastNode (Level.dx T.L) k) (fastNode T.A k) (fastNode (Level.dx T.A) k)
    (atZero P.b k) (Model.const k) (atZero P.V k) (atZero P.ρ k) (atZero P.β k) (fastNode (Level.dx T.F) k)
end Box
end Full77.Table
