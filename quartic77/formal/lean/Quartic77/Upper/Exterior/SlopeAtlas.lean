import Quartic77.Upper.Exterior.SlopeSlot
import Quartic77.Upper.Exterior.SlopeMarks

/-! # Coverage of the divided branch by the certified contact intervals -/
namespace Lower77.Box
open Quartic77.Fixed Set Rise
open Gate (place)
set_option autoImplicit false
variable {F x : ℝ} {u v : ℤ}

theorem trace_hit {α : Type} {e : α → Span} {xs : List α} (he : trace e xs u v)
    (hn : xs ≠ []) (h : x ∈ Icc (place u) (place v)) :
    ∃ a ∈ xs, x ∈ Icc (place (e a).l) (place (e a).r) := by
  induction xs generalizing u with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨hl,hr⟩ := trace_cons he
    rcases le_or_gt x (place (e a).r) with ha|ha
    · exact ⟨a,by simp,by rw [hl]; exact ⟨h.1,ha⟩⟩
    have hne : xs ≠ [] := by
      rintro rfl
      have heq : v=(e a).r := (List.cons.inj hr).1
      rw [heq] at h
      exact ha.not_ge h.2
    obtain ⟨q,hq,hv⟩ := ih hr hne ⟨ha.le,h.2⟩
    exact ⟨q,List.mem_cons_of_mem _ hq,hv⟩

def Result.span (p : Result) : Span := ⟨p.l,p.r⟩

structure Atlas where
  first : Mark
  last : Mark
  rows : List Result

namespace Atlas
variable {a : Atlas} {g : Gate} {i : Bool}

def Check (a : Atlas) :=
  a.first.Check ∧ a.last.Check ∧ 0 < a.rows.length ∧ trace Result.span a.rows a.first.t a.last.t
  deriving Decidable

structure Sound (a : Atlas) : Prop where
  ok : a.Check
  valid : ∀ t ∈ a.rows, t.Sound

def CheckGate (a : Atlas) (g : Gate) (i : Bool) :=
  a.first.t ≤ g.l ∧ g.r ≤ a.last.t ∧ a.rows.all (fun z => decide (g.accept z i)) = true
  deriving Decidable

theorem gate (ha : a.Sound) (hg : a.CheckGate g i)
    (ht : Good F) (hs : Safe F) (hf : l F ∈ g.zone) :
    g.bound ≤ Gate.orient g.positive (Stack.target i F) := by
  have hm : l F ∈ Icc (place a.first.t) (place a.last.t) :=
    ⟨(Gate.place_le hg.1).trans hf.1,hf.2.trans (Gate.place_le hg.2.1)⟩
  obtain ⟨t,hm,hx⟩ := trace_hit ha.ok.2.2.2 (List.ne_nil_of_length_pos ha.ok.2.2.1) hm
  have hh := of_decide_eq_true (List.all_eq_true.mp hg.2.2 t hm)
  exact hh.bound (ha.valid _ hm) ht hs hf hx

theorem height_gate {x y : Mark} {k : ℤ} (ha : a.Sound) (hx : x.Check) (hy : y.Check)
    (hg : a.CheckGate ⟨x.t,y.t,i,k⟩ true) (hF : F ∈ Icc x.level y.level)
    (hf : h F ∈ Peak77.Scalar.strip false) : place k ≤ Rise.slope i F := by
  obtain ⟨ht,hs⟩ := nearby hf
  exact gate ha hg ht hs.self_of_nhds ((in_height ht hx.left hy.left).mp hF)

end Atlas

structure Lane where
  label : Fin 8
  sign : Bool
  p : Mark
  a : Mark
  b : Mark
  c : Mark
  d : Mark
  k : ℤ

namespace Lane
variable {q : Lane} {w : Atlas} {W : Peak77.WindowData false 8}
def span (q : Lane) : Span := ⟨q.p.t,q.d.t⟩
def regular (q : Lane) : Gate := ⟨q.p.t,q.c.t,q.sign,1⟩
def strong (q : Lane) : Gate := ⟨q.a.t,q.b.t,q.sign,2*q.k⟩
def short (q : Lane) : Gate := ⟨q.c.t,q.d.t,q.sign,-q.k⟩
def Points (q : Lane) :=
  q.p.Check ∧ q.a.Check ∧ q.b.Check ∧ q.c.Check ∧ q.d.Check ∧
    q.a.t ≤ q.b.t ∧ q.b.t ≤ q.c.t ∧ q.c.t ≤ q.d.t ∧ 1 ≤ q.k ∧
    q.d.high-q.a.low ≤ 1000000000 ∧ 6*(q.d.high-q.c.low) ≤ q.b.low-q.a.high
  deriving Decidable

def Check (q : Lane) (w : Atlas) :=
  q.Points ∧ w.CheckGate q.regular true ∧ w.CheckGate q.strong true ∧ w.CheckGate q.short true
  deriving Decidable

def Matches (q : Lane) (W : Peak77.WindowData false 8) :=
  q.p.level ≤ low W q.label ∧ high W q.label ≤ q.a.level

theorem Check.run (h : q.Check w) (hs : w.Sound) (hm : q.Matches W) :
    Run W q.label q.sign q.p.level q.a.level q.b.level q.c.level q.d.level (place q.k) := by
  obtain ⟨⟨hp,ha,hb,hc,hd,h₁,h₂,h₃,hk,hl,ho⟩,hu,hv,hr⟩ := h
  refine ⟨hm.1,hm.2,ha.le hb h₁,hb.le hc h₂,hc.le hd h₃,?_,?_,
    dev_small.trans (Gate.place_le hk),?_,?_,?_⟩
  · rw [Chart.m_eq]
    have hh := Mark.value_le hl
    have hx := ha.bounds.1
    have hy := hd.bounds.2
    unfold Mark.value at hh hx hy
    push_cast at hh
    linarith only [hh,hx,hy]
  · have hh := Mark.value_le ho
    have hx := ha.bounds.2
    have hy := hb.bounds.1
    have hz := hc.bounds.1
    have ht := hd.bounds.2
    unfold Mark.value at hh hx hy hz ht
    push_cast at hh
    linarith only [hh,hx,hy,hz,ht]
  · intro t ht hf
    exact dev_small.trans (Atlas.height_gate hs hp hc hu ht hf)
  · intro t ht hf
    have he := Atlas.height_gate hs ha hb hv ht hf
    rwa [show place (2*q.k)=2*place q.k by unfold place Quartic77.Packed.real;push_cast;ring] at he
  · intro t ht hf
    have he := Atlas.height_gate hs hc hd hr ht hf
    rwa [show place (-q.k)= -place q.k by unfold place Quartic77.Packed.real;push_cast;ring] at he

theorem Check.window (h : q.Check w) (hs : w.Sound) (hm : q.Matches W)
    (hf : Lower77.h F ∈ Peak77.Scalar.strip false) (he : |test F| ≤ dev)
    (hv : l F ∈ Icc (place q.p.t) (place q.d.t)) :
    Lower77.h F ∈ Icc (W.lo q.label) (W.hi q.label) := by
  apply (h.run hs hm).window hf he
  exact (in_height (nearby hf).1 h.1.1.left h.1.2.2.2.2.1.left).mpr hv

end Lane
end Lower77.Box
