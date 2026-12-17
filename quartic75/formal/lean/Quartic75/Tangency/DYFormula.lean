import Quartic75.Tangency.DYResult

/-!
# Finite algebraic recurrence for the chord

Lists run in increasing Taylor degree. Integer constants in the expressions
are kept separately, so operations with zero and one can be skipped.
-/

namespace ChordFormula
open Quartic75
noncomputable section

inductive Term
  | int : ℤ → Term
  | real : ℝ → Term

namespace Term

def val : Term → ℝ
  | int n => n
  | real x => x

instance (n) : OfNat Term n := ⟨int n⟩
instance : Neg Term where
  neg
    | int n => int (-n)
    | real x => real (-x)

def plusInt (x : ℝ) (n : ℤ) : Term :=
  if n = 0 then real x else real (x+(n:ℝ))

instance : Add Term where
  add
    | int n, int m => int (n+m)
    | int n, real y => plusInt y n
    | real x, int n => plusInt x n
    | real x, real y => real (x+y)

instance : Sub Term := ⟨fun x y => x + (-y)⟩

def timesNat (n : ℕ) (x : ℝ) : Term :=
  if n = 0 then int 0 else if n = 1 then real x else real ((n:ℝ)*x)

def timesInt (n : ℤ) (x : ℝ) : Term :=
  if n < 0 then -(timesNat n.natAbs x) else timesNat n.natAbs x

instance : Mul Term where
  mul
    | int n, int m => int (n*m)
    | int n, real y => timesInt n y
    | real x, int n => timesInt n x
    | real x, real y => real (x*y)

def inv (t : Term) : Term := real (t.val)⁻¹

def divide (x : Term) (n : ℕ) : Term :=
  if n = 1 then x else real (x.val / (↑(n:ℤ):ℝ))

end Term

def datum (x : ℚ) : Term := Term.real x

abbrev Row := List Term

def tab (n : ℕ) (f : ℕ → Term) : Row := (List.range n).map f
def atD (r : Row) (i : ℕ) : Term := r.getD i 0

def sumN (n : ℕ) (f : ℕ → Term) : Term :=
  (List.range n).foldl (fun z i => z + f i) 0

def byOrder (n : ℕ) (f : Row → ℕ → Term) : Row :=
  (List.range n).foldl (fun r i => r ++ [f r i]) []

def add (u v : Row) : Row :=
  let (a,b) := if u.length < v.length then (v,u) else (u,v)
  tab a.length fun i => atD a i + atD b i

def mul (u v : Row) : Row :=
  tab (u.length + v.length - 1) fun n =>
    sumN (min u.length (n+1)) fun i => atD u i * atD v (n-i)

def times (s : Term) (a : Row) : Row := a.map fun x => s*x

def deriv (a : Row) : Row :=
  tab (a.length-1) fun i => Term.int (i+1) * atD a (i+1)

def quotient (a b : Row) (n : ℕ) (negative := false) : Row :=
  let d := atD b 0
  let u := if negative then -(-d).inv else d.inv
  byOrder n fun r i =>
    let v := sumN (min i (b.length-1)) fun j => atD b (j+1) * atD r (i-(j+1))
    (atD a i - v)*u

def quad (a b c : Term) (x : Row) : Row :=
  add [a] (mul x (add [b] (times c x)))

def x : Term := Term.real Dyadic.Contact.xi
def p : Term := datum Data.p
def q : Term := datum Data.q
def d : Term := datum Data.d
def t : Term := datum Data.t
def m : Term := datum Data.m
def c : Term := (1-t*t)*(1+t*t).inv
def e : Term := 2*t*(1+t*t).inv
def X : Row := [x,1]
def Q : Row := [1-d*d-x*x,-2*x,-1]
def U : Row := [c*x+e*d,c]
def W : Row := [e*x-c*d,e]
def K : Row :=
  let k0 := 1-(p*e*e+q*c*c)*d*d
  let k1 := 2*(q-p)*c*e*d
  let k2 := -(p*c*c+q*e*e)
  [(k2*x+k1)*x+k0,2*k2*x+k1,k2]

def A (a b c : ℚ) := quad (datum a) (datum b) (datum c) Q
def E := add (mul (A Data.a0 Data.a1 Data.a2) W)
  (times (-1) (mul (A Data.a3 Data.a4 Data.a5) U))
def T := add [datum Data.t0]
  (mul X (quad (datum Data.t1) (datum Data.t3) (datum Data.t5) (mul X X)))
def Fp (n : ℕ) : Row :=
  let num := add (times m (add E (times (-(datum Data.g)) K))) (times (-1) T)
  deriv (quotient num (mul Q K) (n+1))

def side (a b c : ℚ) (u : Row) (neg : Bool) (n l : ℕ) : Row :=
  let H := quad ((m-1)*datum a) (m*datum b) ((2*m+3).divide 2 * datum c) Q
  let num := mul (mul (deriv Q) H) u
  let z := quotient num (mul Q (mul Q K)) n
  let den := times (if neg then -(q-p) else q-p) (mul u u)
  (List.range l).foldl (fun h _ => quotient (mul K h) den n neg) z

def B (n l : ℕ) : Row :=
  add (side Data.a0 Data.a1 Data.a2 W true n l)
    (times (-1) (side Data.a3 Data.a4 Data.a5 U false n l))

def beta (n : ℕ) : Row :=
  let fp := add (quotient (deriv Q) Q (n+1))
    (times m.inv (quotient (deriv K) K (n+1)))
  tab n fun i => (-(atD fp (i+1))).divide (i+2)

def P (k : ℕ) : Row :=
  let b := beta (2*k+1)
  let bi := (atD b 0).inv
  let s := (Term.real (Real.sqrt (atD b 0).val)).inv
  let u := (List.range k).foldl (fun v _ => v*bi) s
  byOrder (2*k+1) fun r h =>
    if h = 0 then u else
      let z := sumN h fun i =>
        let t : ℤ := (1-2*(k:ℤ))*((i:ℤ)+1) - 2*(h:ℤ)
        Term.int t * (bi * atD b (i+1)) * atD r (h-(i+1))
      z.divide (2*h)

def dot (k : ℕ) (w : Row) : Term :=
  sumN (2*k+1) fun i => atD (P k) (2*k-i) * atD w i

def gamma (j l : ℕ) : ℤ :=
  ((List.range (l+1)).map fun r =>
    (-1:ℤ)^(l-r) * l.choose r * (1-(r:ℤ))^j).sum

def halfBinom : ℕ → ℤ
  | 0 => 1
  | i+1 => (6-4*(i+1:ℕ))*halfBinom i / (i+1:ℕ)

def mterm : ℕ → Term
  | 0 => 1
  | i+1 => (mterm i * m).divide (i+1)

def weightedMoment (k j : ℕ) : Term :=
  let v := sumN (j+1) fun l =>
    Term.int (4^(j-l) * gamma j l * halfBinom l) * dot k (B (2*k+1) l)
  let t := mterm j * v.divide (4^j)
  let t := if j=1 then t - dot k (Fp (2*k+1)) else t
  let a := 2^(2*j+1) * (2*k).factorial * j.factorial * (k+j).factorial
  let h := k.factorial * (2*k+2*j+1).factorial
  (Term.int a * t).divide h

def coefficient (n : ℕ) : ℝ :=
  (sumN n fun k => weightedMoment k (n-k)).val

end
end ChordFormula
