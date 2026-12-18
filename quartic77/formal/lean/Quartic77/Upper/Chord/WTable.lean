import Quartic77.Upper.Chord.WData

/-! # A weighted residual bound for the extended rectangle -/
namespace Quartic77.Chord.Wide

def row (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::p => |c| * (10^8)^n + row (n-1) p

def mass (n : ℕ) : Bi → ℤ
  | [] => 0
  | c::p => row n c + mass (n-2) p / 5 + 1

def budget := mass 20 residual.data + |residual.err| * (10^8)^20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem budget_le : 32^20*budget ≤ 1000*M := by decide +kernel

end Quartic77.Chord.Wide
