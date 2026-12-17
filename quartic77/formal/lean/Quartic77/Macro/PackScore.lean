import Quartic77.Macro.PackPanel
import Quartic77.Macro.PackArc

/-! # Reading enclosures from integer arithmetic -/
namespace Low77.Packed
open Set Turn
noncomputable section
def value (n : ℤ) : ℝ := n/(S:ℝ)
end
def score (v : Box) (w tol : ℤ) : Prop :=
  |v.value-w|+v.err ≤ tol deriving Decidable
theorem Box.Fit.read {x : ℝ} {a : Box} {v e : ℤ} (h : a.Fit x) (hp : score a v e) :
    |x-Packed.value v| ≤ Packed.value e := by
  have hh : |(a.value:ℝ)-v| + a.err ≤ e := by exact_mod_cast hp
  have hv := abs_sub_le ((S:ℝ)*x) a.value v
  unfold Box.Fit at h
  rw [Packed.value,Packed.value,le_div_iff₀ Model.Sr,←abs_of_pos Model.Sr,←abs_mul,
    abs_of_pos Model.Sr,sub_mul,div_mul_cancel₀ _ Model.Sr.ne',mul_comm x]
  linarith only [h,hh,hv]

structure Chord where
  start : Model
  stop : Model
  params : ArcData

structure Chord.Fit (b : Chord) (F : ℝ) : Prop where
  start : Covers b.start (mark F false)
  stop : Covers b.stop (mark F true)
  params : ∀ t, b.params.Fit t F

def result (p : Tree) (w : Coeff) (a : Chord) (v : Bool) :=
  p.check (arc w a.params v) a.start a.stop

theorem result_fit {F : ℝ} (h : Regular F) {w : Coeff} (hw : ∀ t, w.Fit t)
    {b : Chord} (hb : b.Fit F) (p : Tree) (v : Bool) :
    (result p w b v).Fit (Turn.arc v F) := by
  apply p.fit _ (mark_order F) hb.start hb.stop
  intro s hs
  have hs' : |s| ≤ y F true := abs_le.mpr ⟨(neg_le_neg h.high.span.ys).trans hs.1,hs.2⟩
  have hi := h.high.span.interior hs'
  exact ⟨(hi.kernel_cont true v).sub (hi.kernel_cont false v),
    fun t ht _ ha => arc_fit h hs' ht (hw t) (hb.params t) ha v⟩
end Low77.Packed
