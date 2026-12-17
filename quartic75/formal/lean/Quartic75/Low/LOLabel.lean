import Quartic75.Low.LOInputs
import Quartic75.Low.LOJoin

/-! # Transport to deficits and separation from the previous central windows -/
namespace LowChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

def lo (j : Fin 4) := Chart.T - Real.log (stop j)
def hi (j : Fin 4) := Chart.T - Real.log (start j)

theorem ordered (j : Fin 4) : 2/1000 < lo j ∧ lo j < hi j ∧ hi j < 51 :=
  ⟨(stop_window j).good.range.1,
    sub_lt_sub_left (Real.log_lt_log (start_pos j) (endpoints j).2.1) _,
    (start_window j).good.range.2⟩

theorem apart {j k : Fin 4} (h : j < k) : hi j < lo k :=
  sub_lt_sub_left (Real.log_lt_log (stop_pos k) (disjoint h)) _

private theorem recip : 1/Center75.G ≤ 1 := by
  have he := Center75.G_ge 0 (by decide)
  rw [pow_zero] at he
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one he

private theorem relabel {j : Fin 4} (b : Bracket j) {t : ℝ} (ht : t ∈ Icc (lo j) (hi j)) :
    1/Center75.G < |deriv Center75.Nominal.test t| := by
  let F := Chart.T-t
  have hq : Chart.T-F = t := sub_sub_cancel _ _
  have ha : start j ≤ Real.exp F := by
    rw [← Real.log_le_iff_le_exp (start_pos j)]
    dsimp only [lo,hi,F] at ht ⊢
    linarith only [ht.2]
  have hb : Real.exp F ≤ stop j := by
    rw [← Real.le_log_iff_exp_le (stop_pos j)]
    dsimp only [lo,hi,F] at ht ⊢
    linarith only [ht.1]
  have hs := (Center75.Nominal.smooth (window_of_interval ha hb).good.range).differentiableAt_one
  have he : deriv test F = deriv Center75.Nominal.test (Chart.T-F) * (-1) :=
    (hs.hasDerivAt.comp F ((hasDerivAt_id' F).const_sub Chart.T)).deriv
  have h := b.slope F ha hb
  rw [he,hq,mul_neg_one,abs_neg] at h
  exact recip.trans_lt h

variable {n : ℕ}

def lowWindows (p : Fin n → Fin 4) (hp : StrictMono p) (b : ∀ j, Bracket (p j)) :
    Center75.WindowData n where
  lo j := lo (p j)
  hi j := hi (p j)
  sign j := direction (p j)
  abs_sign j := direction_abs (p j)
  windows j := ordered (p j)
  separated := fun hj => apart (hp hj)
  left j := (b j).left.trans_le (neg_le_neg recip)
  right j := recip.trans_lt (b j).right
  slope j _ ht := relabel (b j) ht

theorem Window.deep_below {F s : ℝ} (hf : Window F) (hs : DeepChord.Good s) :
    DeepChord.h s < Chart.T-F := by
  have hr := strip_right (hf.mem true)
  have hx : DeepChord.x true s ∈ Ioo (x false F) (x true F) :=
    ⟨by linarith only [hf.good.left,hs.right.1],by linarith only [hs.right.2,hr.1]⟩
  have hd := hf.good.contacts.above hx
  rw [hs.contacts.right] at hd
  linarith only [hd]

theorem separated (e : LateChord.Cert.AllEvidence) (q : DeepChord.Bracket)
    (i : Fin 7) (j : Fin 4) : (DeepChord.windows e q).hi i < lo j := by
  change Fin.snoc (α:=fun _ => ℝ) e.windows.hi (DeepChord.h q.lo) i < lo j
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (stop_window j).deep_below q.good_lo
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact (DeepChord.separated e q i).trans ((stop_window j).deep_below q.good_hi)

def windows (e : LateChord.Cert.AllEvidence) (q : DeepChord.Bracket)
    (p : Fin n → Fin 4) (hp : StrictMono p) (b : ∀ j, Bracket (p j)) :
    Center75.WindowData (7+n) :=
  (DeepChord.windows e q).append (lowWindows p hp b) (fun i j => separated e q i (p j))

end
end LowChord

