import Quartic77.Upper.Full.GridEstimate

/-! Assemble short adjacent blocks of digits first to limit the size
of intermediate integers. -/
namespace Whole77.Bivariate
open MidChord.Poly (P atZ)
open Full77.Level (Rows)
open Full77.Pack (unit)
set_option autoImplicit false

def pairRow (b : ℕ) : P → P → P
  | p,[] => p
  | [], x::q => (x <<< b)::pairRow b [] q
  | x::p, y::q => (x+(y <<< b))::pairRow b p q

def pairs (b : ℕ) : Rows → Rows
  | [] => []
  | [p] => [p]
  | p::q::rs => pairRow b p q::pairs b rs
def serial (b : ℕ) : Rows → P
  | [] => []
  | p::rs => pairRow b p (serial b rs)
def merge : ℕ → ℕ → Rows → P
  | 0,b,rs => serial b rs
  | n+1,b,rs => merge n (b+b) (pairs b rs)
def digits (l : Layout) (j : ℕ) : Rows → ℕ → Rows
  | [],_ => []
  | p::rs,i => if i<l.stride then compact (Full77.Pack.rounded (bits l j i) p)::digits l j rs (i+1) else []
def readFast (l : Layout) (j : ℕ) (p : Rows) : Grid l :=
  { read l j p 0 with code:=Full77.Packed.packShift 10 (l.block*l.stride) (merge 9 l.block (digits l j p 0)) }

theorem pairRow_eq (b : ℕ) (p q : P) (x : ℤ) : atZ (pairRow b p q) x=atZ p x+unit b*atZ q x := by
  induction q generalizing p with
  | nil => simp [pairRow,atZ]
  | cons c q ih =>
    cases p with
    | nil => rw [pairRow,atZ,atZ,ih,atZ,atZ,Int.shiftLeft_eq];unfold unit;ring
    | cons a p => rw [pairRow,atZ,ih,atZ,atZ,Int.shiftLeft_eq];unfold unit;ring

def poly (x y : ℤ) : Rows → ℤ
  | [] => 0
  | p::rs => atZ p x+y*poly x y rs
theorem serial_eq (b : ℕ) (rs : Rows) (x : ℤ) : atZ (serial b rs) x=poly x (unit b) rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih => rw [serial,pairRow_eq,ih,poly]
theorem pairs_eq (b : ℕ) (rs : Rows) (x : ℤ) : poly x (unit (b+b)) (pairs b rs)=poly x (unit b) rs := by
  induction rs using List.twoStepInduction with
  | nil => rfl
  | singleton p => simp [pairs,poly]
  | cons_cons p q rs ih _ =>
    rw [pairs,poly,ih,poly,poly,pairRow_eq,Full77.Pack.unit_add]
    ring
theorem merge_eq (n b : ℕ) (rs : Rows) (x : ℤ) : atZ (merge n b rs) x=poly x (unit b) rs := by
  induction n generalizing b rs with
  | zero => exact serial_eq b rs x
  | succ n ih => rw [merge,ih,pairs_eq]

theorem after (l : Layout) (j i : ℕ) (p : Rows) (hh : l.stride ≤ i) : (read l j p i).code=0 := by
  induction p generalizing i with
  | nil => change l.S*0=0;ring
  | cons a p ih =>
    change (wave l (compact (Full77.Pack.rounded (bits l j i) a)) i).code+(read l j p (i+1)).code=0
    rw [wave,if_neg hh.not_gt,ih (i+1) (by omega)]
    rfl
theorem digits_eq (l : Layout) (j i : ℕ) (p : Rows) :
    (read l j p i).code=unit (l.block*i)*poly (unit (l.block*l.stride)) (unit l.block) (digits l j p i) := by
  induction p generalizing i with
  | nil => change l.S*0=_*0;ring
  | cons a p ih =>
    rw [digits]
    split_ifs with h
    · change (wave l (compact (Full77.Pack.rounded (bits l j i) a)) i).code+(read l j p (i+1)).code=_
      rw [wave,if_pos h,ih,poly]
      dsimp only
      rw [Full77.Packed.packShift_eq,Full77.Packed.balanced_eq,Int.shiftLeft_eq,Nat.mul_succ,Full77.Pack.unit_add]
      unfold unit
      ring
    · rw [after l j i _ (le_of_not_gt h),poly,mul_zero]

theorem fast_read (l : Layout) (j : ℕ) (p : Rows) : readFast l j p=read l j p 0 := by
  have h := digits_eq l j 0 p
  rw [Nat.mul_zero,show unit 0=1 from rfl,one_mul] at h
  rw [readFast,Full77.Packed.packShift_eq,Full77.Packed.balanced_eq,merge_eq,←h]

end Whole77.Bivariate

namespace Whole77.Broad
open Bivariate

def fastSee (l : Layout) (j : ℕ) := {see l j with see:=readFast l j}
theorem fastSee_eq (l : Layout) (j : ℕ) : fastSee l j=see l j := by
  unfold fastSee
  rw [show readFast l j=(see l j).see from funext (fast_read _ _)]

def Run.test (u : Run) (s : Slab) (p : Panel) (o : Op) : Prop :=
  u.layout.bits ≤ 2240 ∧ 0 < u.den ∧ (((fastSee u.layout u.level).point s p).act o).check u.precision u.den
  deriving Decidable
def Run.ok (u : Run) (s : Slab) (p : Panel) : Prop :=
  u.test s p .turn ∧ u.test s p .guide ∧ u.test s p .score
  deriving Decidable

theorem Run.cert {u : Run} {s : Slab} {p : Panel} (h : u.ok s p) : u.checkedAll s p := by
  unfold Run.ok Run.test at h
  rw [fastSee_eq] at h
  exact h

end Whole77.Broad
