import Quartic77.Upper.Exterior.Packed

/-!
# Natural-number Horner evaluation of signed proposals

The two nonnegative accumulators avoid repeated sign conversions
on the large intermediate integers.
-/
namespace Quartic77.Packed
open MidChord.Poly (P wt atZ)
set_option autoImplicit false

private def part (b : Bool) (x : ℤ) : ℕ := if b then x.toNat else (-x).toNat

private def row (b : Bool) (y : ℕ) : P → ℕ
  | [] => 0
  | a::p => part b a+y*row b y p

private def table (b : Bool) (x y : ℕ) : Poly → ℕ
  | [] => 0
  | a::p => row b y a+x*table b x y p

private def massRow : P → ℕ
  | [] => 0
  | a::p => a.natAbs+massRow p

private def massAll : Poly → ℕ
  | [] => 0
  | a::p => massRow a+massAll p

def fastP (g : Grid) (n : ℕ) (p : Poly) : Code g :=
  let r := radix g.bits
  let h := r^g.width
  ⟨(table true h r p:ℤ)-table false h r p,massAll p,p.length-1,width p,n,0⟩

private theorem part_eq (a : ℤ) : (part true a:ℤ)-part false a = a := by
  unfold part
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

private theorem row_eq (y : ℕ) (p : P) : (row true y p:ℤ)-row false y p = atZ p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [row,row,atZ,←ih]
    push_cast
    linarith only [part_eq a]

private theorem table_eq (x y : ℕ) (p : Poly) :
    (table true x y p:ℤ)-table false x y p = pack p x y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [table,table,pack,←ih]
    push_cast
    linarith only [row_eq y a]

private theorem massRow_eq (p : P) : (massRow p:ℤ) = wt p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [massRow,wt,Nat.cast_add,ih]

private theorem massAll_eq (p : Poly) : (massAll p:ℤ) = mass p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [massAll,mass,Nat.cast_add,massRow_eq,ih]

theorem fastP_eq (g : Grid) (n : ℕ) (p : Poly) : fastP g n p = exactP g n p := by
  simp only [fastP,exactP,table_eq,massAll_eq,Nat.cast_pow,Grid.u,Grid.v]

theorem Fits.fastP (g : Grid) (n : ℕ) (p : Poly) (u v : ℝ) :
    Fits u v (fastP g n p) (val n p u v) := by
  rw [fastP_eq]; exact Fits.exactP _ _ _ _ _

end Quartic77.Packed
