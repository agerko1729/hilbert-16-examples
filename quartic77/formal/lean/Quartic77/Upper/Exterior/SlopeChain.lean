import Quartic77.Upper.Exterior.SlopeMidArea
import Quartic77.Upper.Exterior.SlopeArmArea
import Quartic77.Upper.Exterior.SlopeWall

/-! # Chaining power and integral estimates on a partition -/
namespace Lower77.Box
open Quartic77.Fixed Quartic77.Packed Flow Coeff Set
set_option autoImplicit false
variable {F u v ε : ℝ} {s : Shape}

def trace {α : Type} (f : α → Span) (ls : List α) (l r : ℤ) :=
  ls.map (fun t => (f t).l) ++ [r] = l::ls.map (fun t => (f t).r)
  deriving Decidable

theorem trace_cons {α : Type} {f : α → Span} {ls : List α} {x : α} {l r : ℤ}
    (h : trace f (x::ls) l r) : (f x).l = l ∧ trace f ls (f x).r r := by
  simpa only [trace,List.map_cons,List.cons_append,List.cons.injEq] using h

theorem area_sum {α : Type} {f : α → Span} {g : α → Proposal} {ls : List α} {l r : ℤ}
    (h : trace f ls l r) (p : ℤ → ℝ)
    (he : ∀ t ∈ ls, |(g t).area u-(p (f t).r-p (f t).l)| ≤ ε) :
    |(ls.map (fun t => (g t).area u)).sum-(p r-p l)| ≤ ls.length*ε := by
  induction ls generalizing l with
  | nil =>
    have hf : l = r := (List.cons.inj h).1.symm
    simp [hf]
  | cons x ls ih =>
    obtain ⟨hl,hk⟩ := trace_cons h
    have ha := he x (by simp)
    rw [hl] at ha
    have hb := ih hk (fun t ht => he t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,abs_le]
    exact ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1],
      by linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2]⟩

def next (y : Proposal) : List Middle → Proposal
  | [] => y
  | x::_ => x.k

def links (s : Shape) (y : Proposal) : List Middle → Bool
  | [] => true
  | x::ls => decide (s.link x.k (next y ls)) && links s y ls

theorem propagate (hs : Shape.Valid F s u) (y : Proposal) (ls : List Middle) {l r : ℤ}
    (ha : ∀ x ∈ ls, x.Power s) (hl : links s y ls = true) (hr : trace Middle.span ls l r)
    (hp : |(next y ls).fn u (-1)-kAt F ((s.prop u).center (Span.time l))| ≤ ε)
    (hm : ε+ls.length*201*s.eps ≤ 2000000*s.eps) :
    (∀ x ∈ ls, Middle.Bound F s u x) ∧
      |y.fn u (-1)-kAt F ((s.prop u).center (Span.time r))| ≤ 2000000*s.eps := by
  induction ls generalizing l ε with
  | nil =>
    have hf : l = r := (List.cons.inj hr).1.symm
    simp only [hf,next] at hp
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hm
    exact ⟨by simp,hp.trans hm⟩
  | cons w ls ih =>
    obtain ⟨hv,hc⟩ := trace_cons hr
    simp only [links,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hw := ha w (by simp)
    rw [←hv,←w.left,next] at hp
    have he := hw.step hs hp (v:=1) ⟨by norm_num,le_rfl⟩
    rw [w.right] at he
    have h₁ := hl.1.sound hs.u_bound
    have h₂ : |(next y ls).fn u (-1)-kAt F ((s.prop u).center (Span.time w.span.r))| ≤ ε+201*s.eps := by
      linarith only [h₁,he,abs_sub_le ((next y ls).fn u (-1)) (w.k.fn u 1)
        (kAt F ((s.prop u).center (Span.time w.span.r)))]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hm
    have hh := ih (fun t ht => ha t (by simp [ht])) hl.2 hc h₂ (by linarith only [hm])
    have he' : ε ≤ 2000000*s.eps := by
      linarith only [hm,s.eps_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) ls.length) s.eps_pos.le]
    exact ⟨(List.forall_mem_cons.mpr ⟨hw.bound hs hp he',hh.1⟩),hh.2⟩

end Lower77.Box
