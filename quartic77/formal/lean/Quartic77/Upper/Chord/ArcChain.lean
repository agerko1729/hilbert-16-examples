import Quartic77.Upper.Chord.ArcKnot

/-! # Telescoping the mass over a sequence of adjacent contour panels -/
namespace Low77.Arc
open Quartic77.Chord

def Packet.run (w : Packet) (c : ℕ) := (c+50)*2^w.gain+1

def budget : List Packet → ℕ → ℕ
  | [],c => c
  | w::l,c => budget l (w.run c)

def amount : List Packet → Line
  | [] => []
  | w::l => Row.plus w.amount (amount l)

def join : List Packet → Knot → Knot → Bool
  | [],a,b => decide (a=b)
  | w::l,a,b => decide (a=w.knot (-1)) && join l (w.knot 1) b

theorem budget_floor (l : List Packet) (c : ℕ) : c ≤ budget l c := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons w l ih =>
    refine le_trans ?_ (ih (w.run c))
    have hp : 1 ≤ 2^w.gain := Nat.one_le_pow _ _ (by decide)
    have ht := Nat.mul_le_mul_left (c+50) hp
    unfold Packet.run; omega

noncomputable section
variable {u F : ℝ} {n b : ℕ} {r : Bool}

theorem chain (l : List Packet) (hw : ∀ w ∈ l, w.ok r n b) (hn : (2:ℤ)^n ≤ M)
    (hu : |u| ≤ 1) (hf : Good F) {a v : Knot} (hj : join l a v = true) {c : ℕ}
    (hi : |a.pressure n u F| ≤ c/2^b) (ho : ((budget l c:ℕ):ℝ)/2^b ≤ 1/100) :
    |v.pressure n u F| ≤ budget l c/2^b ∧
    |a.value n u F-v.value n u F-lin n (amount l) u| ≤ 4*slopeFac r*l.length*(budget l c/2^b) := by
  induction l generalizing a c with
  | nil =>
    rw [join,decide_eq_true_eq] at hj
    subst a
    exact ⟨hi,by simp [amount,lin,Quartic77.Tangency.IntPoly.eval]⟩
  | cons w l ih =>
    rw [join,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨rfl,hj⟩ := hj
    have hr := Packet.sound (hw w (List.mem_cons_self ..)) hn hu
    have hs (t : Packet) (ht : t ∈ l) := hw t (List.mem_cons_of_mem _ ht)
    have hp : ((c:ℝ)/2^b+50*(1/2^b))*2^w.gain+1/2^b = (w.run c:ℝ)/2^b := by
      unfold Packet.run;push_cast;ring
    have he : (w.run c:ℝ)/2^b ≤ (budget (w::l) c:ℝ)/2^b :=
      div_le_div_of_nonneg_right (by exact_mod_cast budget_floor l (w.run c)) (by positivity)
    have ht : 0 ≤ (1:ℝ)/2^b := by positivity
    rw [knot_const,Int.cast_neg,Int.cast_one] at hi
    have hb := hr.transport.propagate hf hi (t:=1) ⟨by norm_num,le_rfl⟩
    have hc : |(w.knot 1).pressure n u F| ≤ (w.run c:ℝ)/2^b := by
      rw [knot_const,Int.cast_one]
      linarith only [hp,hb,ht]
    obtain ⟨he',hs'⟩ := ih hs hj hc ho
    have hd (i : Bool) := abs_le.mp (hr.error hf hi (hp.le.trans he) ho i)
    have ha : |(w.knot (-1)).value n u F-(w.knot 1).value n u F-lin n w.amount u| ≤
        4*slopeFac r*(budget (w::l) c/2^b) := by
      rw [knot_amount,knot_amount,Int.cast_neg,Int.cast_one,line_amount,abs_le]
      constructor <;> linarith only [(hd true).1,(hd true).2,(hd false).1,(hd false).2]
    refine ⟨he',?_⟩
    rw [budget] at ha
    rw [amount,line_add,List.length_cons,Nat.cast_add,Nat.cast_one,budget,abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hs').1,(abs_le.mp hs').2]

end
end Low77.Arc
