import Quartic77.Upper.Chord.ArcPacket

/-! # Compact storage for coefficient rows

Each row is a sequence of signed binary integers. One byte gives the bit
length, followed by the digits of twice the absolute value plus the sign.
The interpretation of the resulting list is checked separately.
-/
namespace Low77.Arc

def readRow : ℕ → ℕ → List ℤ
  | 0, _ => []
  | i+1, a =>
    let k := a % 256
    let b := a / 256
    let d := b % 2^k
    let v := (d/2:ℕ)
    (if d%2=0 then (v:ℤ) else -(v:ℤ)) :: readRow i (b / 2^k)

def parse (a : ℕ) := readRow (a%256) (a/256)
def table (a : List ℕ) := a.map parse

end Low77.Arc
