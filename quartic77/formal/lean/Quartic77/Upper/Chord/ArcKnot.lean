import Quartic77.Upper.Chord.ArcDigits
import Quartic77.Upper.Chord.ArcSpan

/-! # Polynomial values at the ends of adjacent panels -/
namespace Low77.Arc
open Quartic77.Packed
open Quartic77.Chord Quartic77.Tangency

abbrev Line := List ℤ
def minus (p q : Line) := Row.plus p (Row.scale (-1) q)
def traceP (p : Poly) (k : ℤ) : Line := p.map (fun c => MidChord.Poly.atZ c k)

structure Knot where
  z : Line
  p : Line
  U : Line
  W : Line
  deriving DecidableEq

def Knot.coord (w : Knot) (i : Bool) := if i then w.U else w.W

def Packet.knot (w : Packet) (k : ℤ) : Knot := ⟨traceP w.z k,traceP w.p k,traceP w.U k,traceP w.W k⟩
def Packet.step (w : Packet) (i : Bool) := minus (traceP (w.prim i) 1) (traceP (w.prim i) (-1))
def Packet.amount (w : Packet) := minus (w.step false) (w.step true)

noncomputable section
def lin (n : ℕ) (p : Line) (u : ℝ) := IntPoly.eval p u / 2^n

def Knot.pressure (w : Knot) (n : ℕ) (u F : ℝ) := lin n w.p u - Turn.kAt F (lin n w.z u)
def Knot.value (w : Knot) (n : ℕ) (u F : ℝ) :=
  primitive true F (lin n w.U u)-primitive false F (lin n w.W u)

theorem line_add (n : ℕ) (p q : Line) (u : ℝ) :
    lin n (Row.plus p q) u = lin n p u + lin n q u := by
  unfold lin; rw [Row.plus_eval,add_div]

theorem line_sub (n : ℕ) (p q : Line) (u : ℝ) :
    lin n (minus p q) u = lin n p u - lin n q u := by
  unfold minus lin; rw [Row.plus_eval,Row.scale_eval,Int.cast_neg,Int.cast_one];ring

theorem line_eval (p : Line) (u : ℝ) : MidChord.Poly.ev p u = IntPoly.eval p u := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [MidChord.Poly.ev,IntPoly.eval,ih]

theorem line_pack (n : ℕ) (p : Line) (u : ℝ) : val n [p] 0 u = lin n p u := by
  simp only [val,eval,zero_mul,add_zero,line_eval,lin]

theorem line_at (p : Poly) (k : ℤ) (n : ℕ) (u : ℝ) : lin n (traceP p k) u = val n p u k := by
  unfold lin val
  congr 1
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change (MidChord.Poly.atZ x k:ℝ)+u*IntPoly.eval (traceP xs k) u=_
    rw [eval,ih,MidChord.Poly.atZ_ev]

theorem knot_const (w : Packet) (k : ℤ) (n : ℕ) (u F : ℝ) :
    (w.knot k).pressure n u F = (w.path n u).p k - Turn.kAt F ((w.path n u).z k) := by
  simp only [Knot.pressure,Packet.knot,line_at,Packet.path]

theorem knot_amount (w : Packet) (k : ℤ) (n : ℕ) (u F : ℝ) :
    (w.knot k).value n u F = primitive true F ((w.path n u).coord true k) -
      primitive false F ((w.path n u).coord false k) := by
  simp only [Knot.value,Packet.knot,line_at,Packet.path,Packet.coord,Bool.false_eq_true,↓reduceIte]

theorem line_amount (w : Packet) (n : ℕ) (u : ℝ) :
    lin n w.amount u = (w.path n u).change false - (w.path n u).change true := by
  simp only [Packet.amount,Packet.step,line_sub,line_at,Int.cast_one,Int.cast_neg,Path.change,Packet.path]

end
end Low77.Arc
