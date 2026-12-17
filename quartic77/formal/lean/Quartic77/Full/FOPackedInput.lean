import Quartic77.Full.FOPackTree

/-!
# Precomputing encodings for repeated integer sample levels

The equality with Cache.make is a separate proof obligation. Once
discharged, it permits all node checks to operate on a few integers.
-/
namespace Full77.Packed
open MidChord.Poly
set_option autoImplicit false

def pairShift (b : ℕ) : P → P
  | [] => []
  | [u] => [u]
  | u::v::q => (u+(v <<< b)) :: pairShift b q

private theorem pairShift_eq (b : ℕ) : ∀ q : P, pairShift b q = pair (Pack.unit b) q
  | [] => rfl
  | [_] => rfl
  | u::v::q => by rw [pairShift,pair,pairShift_eq,Int.shiftLeft_eq,mul_comm]; rfl

def slide (b : ℕ) : P → ℤ
  | [] => 0
  | u::q => u + (slide b q <<< b)

private theorem slide_eq (b : ℕ) (p : P) : slide b p = atZ p (Pack.unit b) := by
  induction p with
  | nil => rfl
  | cons u p ih => rw [slide,atZ,Int.shiftLeft_eq,ih,mul_comm]; rfl

def packShift : ℕ → ℕ → P → ℤ
  | 0,b,p => slide b p
  | n+1,b,p => packShift n (b+b) (pairShift b p)

theorem packShift_eq (n b : ℕ) (p : P) : packShift n b p = balanced n (Pack.unit b) p := by
  induction n generalizing b p with
  | zero => exact slide_eq _ _
  | succ n ih => rw [packShift,ih,Pack.unit_add,pairShift_eq,balanced]

def shiftRows (p : Level.Rows) := p.map (packShift 11 slots)

theorem shiftRows_eq (p : Level.Rows) : shiftRows p = packedRows p := by
  unfold shiftRows packedRows
  have h : packShift 11 slots = balanced 8 B := by
    funext r
    rw [packShift_eq,balanced_eq,balanced_eq]; rfl
  rw [h]

structure Cache where
  code : P
  mass : P
  len : ℕ
  tailLen : ℕ
  deriving DecidableEq

namespace Cache

def make (p : Level.Rows) : Cache := ⟨shiftRows p,masses p,maxLen p,maxLen p.tail⟩

def node (c : Cache) (w : ℤ) : Model :=
  ⟨atZ c.code w,c.len,atZ c.mass |w|,0⟩

def nodeDy (c : Cache) (w : ℤ) : Model :=
  ⟨atZ (diff c.code) w,c.tailLen,atZ (diff c.mass) |w|,0⟩

theorem node_eq {p : Level.Rows} {c : Cache} (hc : c = make p) (w : ℤ) :
    c.node w = fastNode p w := by
  rw [hc,make,shiftRows_eq]; rfl

theorem nodeDy_eq {p : Level.Rows} {c : Cache} (hc : c = make p) (w : ℤ) :
    c.nodeDy w = fastNodeDy p w := by
  rw [hc,make,shiftRows_eq]; rfl

end Cache
end Full77.Packed
