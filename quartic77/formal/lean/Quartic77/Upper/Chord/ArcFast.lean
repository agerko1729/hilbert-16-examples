import Quartic77.Upper.Chord.ArcDigits
import Quartic77.Upper.Exterior.PackedFast

/-! # Equivalent packet test with separate positive and negative digits -/
namespace Low77.Arc
open Quartic77.Packed
def Packet.transF (w : Packet) (n : ℕ) :=
  let g : Grid := ⟨2*n+28,1 + width w.z + width w.p⟩
  let f := fastP g n
  f w.z * f (Quartic77.Packed.diff w.p) + (f w.p * f (Quartic77.Packed.diff w.z)).factor 2789

def Packet.relationF (w : Packet) (n : ℕ) (i : Bool) :=
  let g : Grid := ⟨3*n+20,1 + max (max (width w.z) (width w.p)) (2*width (w.coord i))⟩
  let f := fastP g n
  let c := codeC g n i
  let x := f (w.coord i)
  c * f w.z - f w.p - (c - Quartic77.Packed.unit g 1 + coded g n i * (x*x))

def Packet.densF (w : Packet) (n : ℕ) (i : Bool) :=
  let a := width w.z
  let g : Grid := ⟨4*n+45,1 + a + max (max a (width w.p) + width (Quartic77.Packed.diff (w.prim i)))
    (a + width (Quartic77.Packed.diff (w.coord i)))⟩
  let f := fastP g n
  let c := codeC g n i
  let z := f w.z
  let p := f w.p
  let y := f (Quartic77.Packed.diff (w.prim i))
  let x := f (Quartic77.Packed.diff (w.coord i))
  (z * (c*z + p.factor 2789) * y).factor 2 - codeH n i z * x

def Packet.axisF (w : Packet) (r : Bool) (n b : ℕ) (i : Bool) :=
  let a : ℤ := if r then 100 else 100000
  Range n (Quartic77.Packed.diff (w.coord i)) (-2) 2 1 ∧ Range n (Quartic77.Packed.diff (w.prim i)) (-a) a 1 ∧
    (w.relationF n i).Small b ∧ (w.densF n i).Small (b-20)
  deriving Decidable

def Packet.okF (w : Packet) (r : Bool) (n b : ℕ) :=
  Range n w.z (if r then 70 else 4) 150 100 ∧ Range n w.p (-2) 2 1 ∧
    Range n w.gainP 0 (10^6) 1 ∧ (w.transF n).Small b ∧ w.axisF r n b true ∧ w.axisF r n b false
  deriving Decidable


theorem Packet.reduce (w : Packet) (r : Bool) (n b : ℕ) :
    w.okF r n b → w.ok r n b := by
  simp only [Packet.okF,Packet.ok,Packet.axisF,Packet.axis,Packet.relationF,Packet.relation,
    Packet.transF,Packet.trans,Packet.densF,Packet.dens,fastP_eq,imp_self]

end Low77.Arc
