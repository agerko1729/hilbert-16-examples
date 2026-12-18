import Quartic77.Upper.Exterior.SlopeStack

/-! # Reducing each certified panel stack to two univariate polynomials -/
namespace Lower77.Box
open Quartic77.Packed Flow Coeff Set
open MidChord.Poly (P)
set_option autoImplicit false
variable {F u v t : ℝ} {g : Grid} {w : Stack}

def Proposal.areaC (a : Proposal) (g : Grid) := a.edge g 1-a.edge g (-1)
theorem Proposal.area_fit (a : Proposal) (g : Grid) (u v : ℝ) :
    Fits u v (a.areaC g) (a.area u) := (a.last g u v).sub (a.first g u v)

def acc {α : Type} (g : Grid) (f : α → Proposal) : List α → Code g
  | [] => Quartic77.Packed.unit g 0
  | x::ls => (f x).areaC g + acc g f ls

theorem acc_fit {α : Type} (g : Grid) (f : α → Proposal) (ls : List α) (u v : ℝ) :
    Fits u v (acc g f ls) (ls.map (fun t => (f t).area u)).sum := by
  induction ls with
  | nil => simpa only [acc,List.map_nil,List.sum_nil,Int.cast_zero] using Fits.unit g 0 u v
  | cons x ls ih =>
    rw [List.map_cons,List.sum_cons]
    exact ((f x).area_fit g u v).add ih

def Stack.total (w : Stack) (i : Bool) (g : Grid) :=
  let s := acc g Wall.prim w.W
  let x := acc g Middle.iu w.M
  let y := acc g Middle.iw w.M
  if i then s+y-x-w.a.prim.areaC g+w.b.prim.areaC g else -s-y-x

theorem Stack.total_fit (w : Stack) (i : Bool) (g : Grid) (u v : ℝ) :
    Fits u v (w.total i g) (w.guess i u) := by
  have h := acc_fit g Wall.prim w.W u v
  have a := acc_fit g Middle.iu w.M u v
  have b := acc_fit g Middle.iw w.M u v
  cases i
  · exact (h.neg.sub b).sub a
  · exact (((h.add b).sub a).sub (w.a.prim.area_fit g u v)).add (w.b.prim.area_fit g u v)

structure Result where
  l : ℤ
  r : ℤ
  n : ℕ
  exp : ℕ
  major : P
  minor : P

namespace Result
variable {z : Result} {i : Bool}
def sig (z : Result) (i : Bool) := if i then z.major else z.minor
def line (z : Result) (n : ℕ) : P := [(z.l+z.r)*2^(n-51),(z.r-z.l)*2^(n-51)]
noncomputable def low (z : Result) := real 50 z.l
noncomputable def high (z : Result) := real 50 z.r
noncomputable def X (z : Result) (u : ℝ) := (z.low+z.high + (z.high-z.low)*u)/2
noncomputable def val (z : Result) (i : Bool) (u : ℝ) := valX z.n (z.sig i) u

def Check (z : Result) (w : Stack) : Prop :=
  let g := w.s.grid
  z.l < z.r ∧ 51 ≤ w.s.n ∧ w.s.L = z.line w.s.n ∧
    (5+2*w.W.length+4*w.M.length)*2^z.exp ≤ 2^w.s.out ∧
    (codeX g z.n z.major-w.total true g).Small w.s.out ∧
    (codeX g z.n z.minor-w.total false g).Small w.s.out
  deriving Decidable

def Sound (z : Result) : Prop :=
  z.l < z.r ∧ ∀ F, Good F → Safe F → ∀ u, |u| ≤ 1 → z.X u = Lower77.l F →
    ∀ i, |z.val i u-Stack.target i F| ≤ dy z.exp

theorem line_eq (z : Result) {n : ℕ} (hn : 51 ≤ n) (u : ℝ) :
    valX n (z.line n) u = z.X u := by
  have hh : (2:ℝ)^n=2^(n-51)*(2^50*2) := by
    rw [←pow_succ,←pow_add,Nat.sub_add_cancel hn]
  simp only [valX,line,MidChord.Poly.ev,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,
    Int.cast_ofNat,mul_zero,add_zero,X,low,high,real,hh]
  field_simp

theorem Check.sound (h : z.Check w) (hw : w.Pass) : z.Sound := by
  obtain ⟨hl,hn,he,hp,hM,hm⟩ := h
  refine ⟨hl,?_⟩
  intro F ht hs u hu hf i
  have hh : w.s.get w.s.L u = Lower77.l F := by
    rw [Shape.get,he,z.line_eq hn]; exact hf
  have hb := hw.sound ht hs hu hh i
  have hc : (codeX w.s.grid z.n (z.sig i) - w.total i w.s.grid).Small w.s.out := by
    cases i <;> assumption
  have hk := ((Fits.codeX w.s.grid z.n (z.sig i) u 0).sub
    (w.total_fit i w.s.grid u 0)).small hu (by norm_num) hc
  change |z.val i u-w.guess i u| ≤ dy w.s.out at hk
  have hj := (abs_sub_le (z.val i u) (w.guess i u) (Stack.target i F)).trans (add_le_add hk hb)
  refine hj.trans ?_
  have hp' : (5+2*w.W.length+4*w.M.length:ℝ)*2^z.exp ≤ 2^w.s.out := by exact_mod_cast hp
  unfold Stack.error dy
  rw [show (1:ℝ)/2^w.s.out+(4+2*w.W.length+4*w.M.length)*(1/2^w.s.out) =
    (5+2*w.W.length+4*w.M.length)/2^w.s.out by ring,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hp'

theorem Sound.covers (h : z.Sound) (ht : Good F) (hs : Safe F) (hm : Lower77.l F ∈ Icc z.low z.high) :
    ∃ u, |u| ≤ 1 ∧ z.X u = Lower77.l F ∧ ∀ i, |z.val i u-Stack.target i F| ≤ dy z.exp := by
  have hc : Continuous z.X := by unfold X; fun_prop
  have he : Lower77.l F ∈ Icc (z.X (-1)) (z.X 1) := by
    unfold X; constructor <;> linarith only [hm.1,hm.2]
  obtain ⟨v,hv,hf⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn he
  exact ⟨v,abs_le.mpr hv,hf,h.2 F ht hs v (abs_le.mpr hv) hf⟩

end Result
end Lower77.Box

/-! # Compact encoding of proposed coefficients -/
namespace Lower77.Box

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

end Lower77.Box
