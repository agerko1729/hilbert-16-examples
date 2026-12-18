import Quartic77.Upper.Full.Alias

/-! Powers of two for large integer calculations. -/
namespace Whole77.Bivariate
open Full77.Pack
set_option autoImplicit false
def chunk (k : ℕ) : ℤ := (1:ℤ) <<< k

theorem chunk_eq (k : ℕ) : chunk k=unit k := by rw [chunk,Int.shiftLeft_eq,one_mul];rfl

def fastRound (b k n : ℕ) (z : ℤ) : ℤ :=
  let q := (chunk (b*n)-1)/(unit b-1)
  (z+q*(unit k/2)-((z+q*bias b k).toNat &&& (q*(unit k-1)).toNat:ℕ))/unit k

theorem fast_eq (b k n : ℕ) (z : ℤ) : fastRound b k n z = Full77.Pack.round b k n z := by
  unfold fastRound
  rw [chunk_eq];rfl

end Whole77.Bivariate
