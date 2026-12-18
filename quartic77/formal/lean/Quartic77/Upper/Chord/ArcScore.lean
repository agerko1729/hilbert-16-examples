import Quartic77.Upper.Chord.ArcCell
import Quartic77.Upper.Chord.Bernstein
import Quartic77.Upper.Chord.ArcDomain

/-! # A signed lower bound for the weighted period derivative -/
namespace Low77.Arc
open Set Quartic77.Chord Quartic77.Tangency
open Low77.Arc.Data (edge)

def sign (p : Bool) : ℤ := if p then 1 else -1

def Data.score (d : Data) (p : Bool) (v : ℤ) :=
  Row.plus (Row.scale (sign p*10^36*2^d.b) d.estimate)
    [-(v*2^d.b + (d.cost:ℤ)*10^36)*2^d.n]

def Data.checked (d : Data) (p : Bool) (v l r : ℤ) :=
  d.l ≤ l ∧ r ≤ d.r ∧ Ray.check (2*l-d.l-d.r) (2*r-d.l-d.r) (d.r-d.l) (d.score p v)
  deriving Decidable

noncomputable section
variable {d : Data} {x F : ℝ} {l m r v t i : ℤ} {p : Bool}

def test (p : Bool) (v l r : ℤ) : Prop :=
  ∀ F ∈ Exact.middle, Low77.x true F ∈ Icc (edge l) (edge r) → (v:ℝ)/10^36 ≤ (sign p:ℝ)*Exact.S F

theorem edge_le (h : l ≤ r) : edge l ≤ edge r :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem sign_abs (p : Bool) : |(sign p:ℝ)| = 1 := by cases p <;> norm_num [sign]

theorem test.sub (hl : l ≤ m) (hr : i ≤ r) (h : test p v l r) : test p v m i :=
  fun F hf hx => h F hf ⟨(edge_le hl).trans hx.1,hx.2.trans (edge_le hr)⟩

theorem test.glue (h : test p v l m) (g : test p v m r) : test p v l r := by
  intro F hf hx
  rcases le_total (Low77.x true F) (edge m) with he|he
  · exact h F hf ⟨hx.1,he⟩
  · exact g F hf ⟨he,hx.2⟩

theorem Data.score_val (d : Data) (p : Bool) (v : ℤ) (u : ℝ) :
    IntPoly.eval (d.score p v) u = 10^36*2^d.n*2^d.b*
      ((sign p:ℝ)*lin d.n d.estimate u - (d.cost:ℝ)/2^d.b - (v:ℝ)/10^36) := by
  unfold Data.score lin
  rw [Row.plus_eval,Row.scale_eval,IntPoly.eval,IntPoly.eval]
  push_cast
  field_simp
  ring

theorem Data.Ready.ranges (h : d.Ready) (hs : d.checked p v l r) :
    test p v l r := by
  intro f hf hx
  let x := Low77.x true f
  have hx' : x ∈ d.interval := ⟨(edge_le hs.1).trans hx.1,hx.2.trans (edge_le hs.2.1)⟩
  have hh := h.bound (Exact.middle_good hf) hx'
  have ht : |(sign p:ℝ)*(Exact.S f-lin d.n d.estimate (d.param x))| ≤ (d.cost:ℝ)/2^d.b := by
    rw [abs_mul,sign_abs,one_mul];exact hh
  have hv := hs.2.2.holds (x:=d.param x)
    (by unfold Data.param;push_cast;apply div_le_div_of_nonneg_right _ (Data.diff_pos h.valid).le
        change (_:ℝ)/2^22 ≤ x ∧ _ at hx
        linarith only [hx.1])
    (by unfold Data.param;push_cast;apply div_le_div_of_nonneg_right _ (Data.diff_pos h.valid).le
        change _ ∧ x ≤ (_:ℝ)/2^22 at hx
        linarith only [hx.2])
  rw [Data.score_val] at hv
  have he := nonneg_of_mul_nonneg_right hv (by positivity)
  linarith only [he,(abs_le.mp ht).1]

end
end Low77.Arc
