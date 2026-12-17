import Quartic77.Upper.TauAtoms

/-! Enclosure and differentiation of polynomial expressions in a rectangle at the contact. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Tau
open Fixed

open Chord
def Near (x y : ℝ) := |x-(Input.xi:ℝ)| ≤ Clear.dec 380 ∧ |y+(Input.d:ℝ)| ≤ Clear.dec 380

inductive Term where
  | extra (i : Extra)
  | x | y
  | int (n : ℤ)
  | add (u v : Term)
  | sub (u v : Term)
  | mul (u v : Term)
namespace Term
def val (k : Bool) (x y : ℝ) : Term → ℝ
  | .extra i => num k i
  | .x => x
  | .y => y
  | .int n => n
  | .add u v => val k x y u + val k x y v
  | .sub u v => val k x y u - val k x y v
  | .mul u v => val k x y u * val k x y v
def read (b : Box) := (b.data.headD []).headD 0
theorem read_eq (b : Box) : b.data.eval 0 0 = (read b:ℝ) := by
  rcases b with ⟨_ | ⟨_ | ⟨v,w⟩,t⟩,e⟩ <;> simp [read,Bi.eval,Tangency.IntPoly.eval]

def times (a b : Box) : Box :=
  if read a = 0 then ⟨[[0]],a.err*b.lim⟩ else a.prod b

theorem times_ok {a b : Box} {u v : ℝ} (h : a.Within 0 0 u) (g : b.Within 0 0 v) :
    (times a b).Within 0 0 (u*v) := by
  unfold times
  split_ifs with he
  · apply singleton
    rw [Box.Within,read_eq,he,Int.cast_zero,zero_sub,abs_neg] at h
    rw [Int.cast_zero,zero_sub,abs_neg,←mul_assoc,abs_mul,Int.cast_mul]
    exact mul_le_mul h (Box.sizes g (by norm_num) (by norm_num)).1 (abs_nonneg _) ((abs_nonneg _).trans h)
  · exact h.prod g (by norm_num) (by norm_num)

def bd : Term → Box
  | .extra i => enc i
  | .x => raw .x
  | .y => raw .y
  | .int n => Box.int n
  | .add u v => (bd u).plus (bd v)
  | .sub u v => (bd u).minus (bd v)
  | .mul u v => times (bd u) (bd v)
def part (b : Bool) : Term → Term
  | .extra _ | .int _ => int 0
  | .x => if b then int 1 else int 0
  | .y => if b then int 0 else int 1
  | .add u v => add (part b u) (part b v)
  | .sub u v => sub (part b u) (part b v)
  | .mul u v => add (mul (part b u) v) (mul u (part b v))

theorem sound {x y : ℝ} (k : Bool) (h : Near x y) (e : Term) : e.bd.Within 0 0 (e.val k x y) := by
  induction e with
  | extra j => exact numbers j k
  | x => exact bare .x h.1
  | y => exact bare .y (by simpa only [val,Chord.center,Rat.cast_neg,sub_neg_eq_add] using h.2)
  | int n => exact Box.int_ok _ _ _
  | add _ _ u v => exact u.plus v
  | sub _ _ u v => exact u.minus v
  | mul _ _ u v => exact times_ok u v

theorem continuous (k : Bool) (e : Term) : Continuous (fun p : Plane => e.val k p.1 p.2) := by
  induction e with
  | extra _ => exact continuous_const
  | x => exact continuous_fst
  | y => exact continuous_snd
  | int _ => exact continuous_const
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v

theorem der (e : Term) (k b : Bool) {X Y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt X (if b then 1 else 0) t) (hy : HasDerivAt Y (if b then 0 else 1) t) :
    HasDerivAt (fun r => e.val k (X r) (Y r)) ((e.part b).val k (X t) (Y t)) t := by
  induction e with
  | extra i => simpa only [val,part,Int.cast_zero] using hasDerivAt_const t (num k i)
  | int n => simpa only [val,part,Int.cast_zero] using hasDerivAt_const t (n:ℝ)
  | x => cases b <;> simpa [part,val] using hx
  | y => cases b <;> simpa [part,val] using hy
  | add _ _ hu hv => exact hu.add hv
  | sub _ _ hu hv => exact hu.sub hv
  | mul _ _ hu hv => exact hu.mul hv
theorem dx (e : Term) (k : Bool) (x y : ℝ) :
    HasDerivAt (fun t => e.val k t y) ((e.part true).val k x y) x :=
  e.der k true (hasDerivAt_id' x) (hasDerivAt_const x y)
theorem dy (e : Term) (k : Bool) (x y : ℝ) :
    HasDerivAt (fun t => e.val k x t) ((e.part false).val k x y) y :=
  e.der k false (hasDerivAt_const y x) (hasDerivAt_id' y)

def lo (e : Term) := read e.bd - e.bd.err
def hi (e : Term) := read e.bd + e.bd.err

theorem bounds {x y : ℝ} (e : Term) (k : Bool) (h : Near x y) :
    (e.lo:ℝ) ≤ (M:ℝ)*e.val k x y ∧ (M:ℝ)*e.val k x y ≤ e.hi := by
  have he := sound k h e
  rw [Box.Within,read_eq,abs_le] at he
  unfold lo hi
  push_cast
  constructor <;> linarith only [he.1,he.2]
end Term
end Tau

end
end Quartic77.Upper
