import Lean

/-! # Scalar recurrence for a power of a quadratic -/
namespace EllipseRef
set_option autoImplicit false

def S : Int := 2^54216

structure Params where
  u : Int
  v : Int
  x : Int
  y : Int
  init : Int

structure State where
  n : Nat
  prev : Int
  cur : Int
  lo : Int
  hi : Int
  area : Int
  bound : Int
deriving DecidableEq

def Params.first (p : Params) : State :=
  ⟨0,0,p.init,p.init,p.init,p.init,p.init.natAbs⟩

def Params.coeff (p : Params) (s : State) : Int :=
  let n : Int := s.n
  (((p.x-n*p.u)*s.cur+(p.y-n*p.v)*s.prev) / S) / (n+1)

def Params.step (p : Params) (s : State) : State :=
  let i := s.n+1
  let c := p.coeff s
  let sign := if i%2=0 then 1 else -1
  let area := if i%2=0 then c/(↑i+1) else 0
  ⟨i,s.cur,c,s.lo+sign*c,s.hi+c,s.area+area,max s.bound c.natAbs⟩

def Params.run (p : Params) (s : State) : Nat → State
  | 0 => s
  | n+1 => p.run (p.step s) n

theorem Params.run_add (p : Params) (s : State) (n m : Nat) :
    p.run s (n+m) = p.run (p.run s n) m := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, Params.run]
  | succ n ih => rw [Nat.succ_add, Params.run, ih, Params.run]

def Trace (p : Params) (s : State) := ∃ n, p.run p.first n = s

theorem Trace.initial (p : Params) : Trace p p.first := ⟨0,rfl⟩

theorem Trace.next {p : Params} {s s' : State} {n : Nat} (h : Trace p s)
    (step : p.run s n = s') : Trace p s' := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+n, by rw [Params.run_add,hm,step]⟩

def guardDigits : Int := 2^400
def budget : Int := 2^1010

def State.error (s : State) : Int :=
  (s.n:Int)^2 * (2*S+2*guardDigits*s.bound) +
  (4*(s.n:Int)+10000)*(s.prev.natAbs+s.cur.natAbs)*S

abbrev State.Accepted (s : State) := s.error ≤ S*budget ∧ (s.n:Int) ≤ budget

end EllipseRef
