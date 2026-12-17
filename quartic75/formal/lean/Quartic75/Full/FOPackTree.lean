import Quartic75.Full.FOPackedNode

/-!
# Balanced packing of long rows

Pairing adjacent coefficients and squaring the base preserves the
encoding. A fixed number of passes limits the total size of the
intermediate integers when the kernel retains them.
-/
namespace Full75.Packed
open MidChord.Poly
set_option autoImplicit false

def pair (b : ℤ) : P → P
  | [] => []
  | [u] => [u]
  | u::v::q => (u+b*v) :: pair b q

private theorem pair_eq (b : ℤ) : ∀ p : P, atZ (pair b p) (b*b) = atZ p b
  | [] => rfl
  | [u] => by simp [pair,atZ]
  | u::v::q => by rw [pair,atZ,pair_eq b q,atZ,atZ]; ring

def balanced : ℕ → ℤ → P → ℤ
  | 0,b,p => atZ p b
  | n+1,b,p => balanced n (b*b) (pair b p)

theorem balanced_eq (n : ℕ) (b : ℤ) (p : P) : balanced n b p = atZ p b := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih => rw [balanced,ih,pair_eq]

def packedRows (p : Level.Rows) := p.map (balanced 8 B)

theorem packedRows_eq (p : Level.Rows) : packedRows p = Level.atT p B := by
  unfold packedRows Level.atT
  rw [show balanced 8 B = fun q => atZ q B from funext (balanced_eq _ _)]

def fastNode (p : Level.Rows) (w : ℤ) : Model :=
  ⟨atZ (packedRows p) w,maxLen p,atZ (masses p) |w|,0⟩

def fastNodeDy (p : Level.Rows) (w : ℤ) : Model :=
  ⟨atZ (diff (packedRows p)) w,maxLen p.tail,atZ (diff (masses p)) |w|,0⟩

theorem fastNode_eq (p : Level.Rows) (w : ℤ) : fastNode p w = node p w := by
  rw [fastNode,packedRows_eq,node]

theorem fastNodeDy_eq (p : Level.Rows) (w : ℤ) : fastNodeDy p w = node (Level.dy p) w := by
  rw [← nodeDy_eq,nodeDy,fastNodeDy,packedRows_eq]

theorem fastNode_fits (p : Level.Rows) (w : ℤ) (t : ℝ) :
    Model.Fits t (fastNode p w) (Level.val p t w) := by
  rw [fastNode_eq]; exact node_fits _ _ _

theorem fastNodeDy_fits (p : Level.Rows) (w : ℤ) (t : ℝ) :
    Model.Fits t (fastNodeDy p w) (Level.val (Level.dy p) t w) := by
  rw [fastNodeDy_eq]; exact node_fits _ _ _

end Full75.Packed
