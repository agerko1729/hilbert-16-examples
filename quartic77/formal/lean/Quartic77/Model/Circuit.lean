import Quartic77.Model.Box

/-!
# The transport equation for a local primitive

Here D = QK, Rx = m D f_x, Ry = m D f_y and F is m D² times
the curl of the period form. The equation is D Ry P_x − D Rx P_y = F.
We use the same straight-line program on real numbers and on arrays
of integer coefficients with rounding bounds.
-/
namespace Quartic77.Chord

inductive Slot
  | x | y | c | e | p | q | a0 | a1 | a5 | a3 | a4 | g | t0 | t1 | t3 | t5

inductive Word
  | slot : Slot → Word
  | const : ℤ → Word
  | sum : Word → Word → Word
  | sub : Word → Word → Word
  | mul : Word → Word → Word
  | times : ℤ → Word → Word

namespace Word

def real (z : Slot → ℝ) : Word → ℝ
  | .slot i => z i
  | .const a => a
  | .sum p q => real z p + real z q
  | .sub p q => real z p - real z q
  | .mul p q => real z p * real z q
  | .times a p => (a:ℝ)*real z p

def boxes (z : Slot → Box) : Word → Box
  | .slot i => z i
  | .const a => Box.int a
  | .sum p q => (boxes z p).plus (boxes z q)
  | .sub p q => (boxes z p).minus (boxes z q)
  | .mul p q => (boxes z p).prod (boxes z q)
  | .times a p => Box.times a (boxes z p)

theorem sound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    {b : Slot → Box} {z : Slot → ℝ} (h : ∀ i, (b i).Within x y (z i)) (w : Word) :
    (w.boxes b).Within x y (w.real z) := by
  induction w with
  | slot i => exact h i
  | const a => exact Box.int_ok a x y
  | sum _ _ hp hq => exact hp.plus hq
  | sub _ _ hp hq => exact hp.minus hq
  | mul _ _ hp hq => exact hp.prod hq hx hy
  | times a _ hp => exact hp.times a

local infixl:65 " +ₚ " => sum
local infixl:65 " -ₚ " => sub
local infixl:70 " *ₚ " => mul
local infixr:73 " •ₚ " => times
local notation:max "z" => slot

def U := z .c *ₚ z .x -ₚ z .e *ₚ z .y
def W := z .e *ₚ z .x +ₚ z .c *ₚ z .y
def Q := const 1 -ₚ U *ₚ U -ₚ W *ₚ W
def K := const 1 -ₚ z .p *ₚ U *ₚ U -ₚ z .q *ₚ W *ₚ W
def D := Q *ₚ K

def uP := U *ₚ (2789 •ₚ K +ₚ z .p *ₚ Q)
def wQ := W *ₚ (2789 •ₚ K +ₚ z .q *ₚ Q)
def Rx := (-2) •ₚ (z .c *ₚ uP +ₚ z .e *ₚ wQ)
def Ry := 2 •ₚ (z .e *ₚ uP -ₚ z .c *ₚ wQ)
def X := D *ₚ Ry
def Y := D *ₚ Rx

def A := z .a0 +ₚ Q *ₚ (z .a1 +ₚ Q)
def B := z .a3 +ₚ Q *ₚ (z .a4 +ₚ z .a5 *ₚ Q)
def T := z .t0 +ₚ z .x *ₚ (z .t1 +ₚ z .x *ₚ z .x *ₚ
  (z .t3 +ₚ z .t5 *ₚ z .x *ₚ z .x))
def Tp := z .t1 +ₚ z .x *ₚ z .x *ₚ
  (3 •ₚ z .t3 +ₚ 5 •ₚ z .t5 *ₚ z .x *ₚ z .x)
def V := Q *ₚ (W -ₚ z .a5 *ₚ U)
def mu := U *ₚ (V +ₚ 2 •ₚ z .g *ₚ z .p) -ₚ B
def mw := W *ₚ (V +ₚ 2 •ₚ z .g *ₚ z .q) +ₚ A

def R := U *ₚ (2 •ₚ z .a1 +ₚ 5 •ₚ Q) +ₚ W *ₚ (2 •ₚ z .a4 +ₚ 5 •ₚ z .a5 *ₚ Q)
def F := 2789 •ₚ
    (2 •ₚ (U *ₚ (K +ₚ z .p *ₚ Q) *ₚ mw -ₚ W *ₚ (K +ₚ z .q *ₚ Q) *ₚ mu) -ₚ D *ₚ R)
  -ₚ Tp *ₚ Ry -ₚ 11152 •ₚ (T *ₚ (z .q -ₚ z .p) *ₚ U *ₚ W)

end Word
end Quartic77.Chord
