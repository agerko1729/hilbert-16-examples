import Quartic75.Deep.DPContactSlope
import Quartic75.Deep.DPBracket
import Quartic75.Late.LLCount

/-! # Transport from logarithmic turn coordinates to the deficit

The exponential weight contributes N to the logarithmic derivative.
The order of the endpoints and the sign of the bracket both reverse.
-/

namespace DeepChord
open Set Filter Quartic75
open scoped Topology
open Center75.Nominal (test)
noncomputable section
set_option autoImplicit false

variable {l : ℝ}

theorem Good.n_der (hl : Good l) :
    HasDerivAt N (N l + tau l * (deriv test (h l) * deriv h l)) l :=
  (Real.hasDerivAt_exp l).mul
    ((Center75.Nominal.smooth hl.h_bounds).differentiableAt_one.hasDerivAt.comp l
      (h_der l).differentiableAt.hasDerivAt)

theorem Good.net_le (hl : Good l) : |deriv N l - N l| ≤ |deriv test (h l)| := by
  rw [hl.n_der.deriv,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (tau_pos l)]
  have hs : tau l ≤ 1 := by linarith only [hl.scale]
  exact (mul_le_of_le_one_left (by positivity) hs).trans
    (mul_le_of_le_one_right (abs_nonneg _) hl.h_slope)

theorem Good.wide_below (hl : Good l) {b : ℝ} (hb : b ∈ WideChord.right) :
    WideChord.h b < h l := by
  have hs : b ∈ Ioo (x false l) (x true l) :=
    ⟨by linarith only [hl.left.2,hb.1],by linarith only [hl.right.1,hb.2]⟩
  have hr := hl.contacts.above hs
  change Chart.T-Dyadic.Contact.height b < h l
  linarith only [hr]

theorem Good.late_below (hl : Good l) {t : ℝ} (ht : LateChord.Good t) :
    h t < h l := by
  have hs : x true t ∈ Ioo (x false l) (x true l) :=
    ⟨by linarith only [hl.left.2,ht.right.1],by linarith only [hl.right.1,ht.right.2]⟩
  have hr := hl.contacts.above hs
  rw [ht.contacts.right] at hr
  linarith only [hr]

private theorem bound (n : ℕ) (hn : n ≤ 20000) : 1/Center75.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Center75.G_ge n hn)

namespace Bracket
variable (B : Bracket)

private theorem unweight {s : ℝ} (hl : Good l) (hs : 1/10^160 < s*N l) :
    1/Center75.G < s*test (h l) := by
  have hr : tau l ≤ 1 := by linarith only [hl.scale]
  rw [N,mul_left_comm] at hs
  have he : 0 < tau l*(s*test (h l)) :=
    lt_trans (by positivity) hs
  have hp : 0 ≤ s*test (h l) := (pos_of_mul_pos_right he (tau_pos l).le).le
  exact (bound 160 (by decide)).trans_lt
    (hs.trans_le (mul_le_of_le_one_left hp hr))

theorem left : (-B.sign)*test (h B.hi) < -(1/Center75.G) := by
  rw [neg_mul]
  exact neg_lt_neg (unweight B.good_hi B.pos)

theorem right : 1/Center75.G < (-B.sign)*test (h B.lo) := by
  apply unweight B.good_lo
  rw [neg_mul]
  linarith only [B.neg]

theorem slope_h_of_bound
    (hd₂ : ∀ x ∈ Icc B.lo B.hi, DifferentiableAt ℝ (deriv N) x)
    (hd₃ : ∀ x ∈ Icc B.lo B.hi, |deriv (deriv N) x| ≤ 2/10^86)
    {t : ℝ} (ht : t ∈ Icc (h B.hi) (h B.lo)) :
    1/Center75.G < |deriv test t| := by
  have hc : ContinuousOn h (Icc B.lo B.hi) :=
    fun s _ => (h_der s).continuousAt.continuousWithinAt
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc' B.ordered.le hc ht
  have hN := B.net_slope (fun l hl => (B.good _ hl).n_der.differentiableAt)
    hd₂ hd₃ hs
  exact (bound 123 (by decide)).trans_lt (hN.trans_le (B.good _ hs).net_le)

end Bracket

theorem separated (e : LateChord.Cert.AllEvidence) (q : Bracket) (i : Fin 6) :
    e.windows.hi i < h q.hi := by
  induction i using Fin.cases with
  | zero => exact q.good_hi.wide_below WideChord.bracket.mem_hi
  | succ i => exact q.good_hi.late_below (e.brackets i).good_lo

/-- Adjoin a single window beyond every existing one. -/
def appendWindow {n : ℕ} (V : Center75.WindowData n) (U : Center75.WindowData 1)
    (hs : ∀ i, V.hi i < U.lo 0) : Center75.WindowData (n+1) where
  lo := Fin.snoc V.lo (U.lo 0)
  hi := Fin.snoc V.hi (U.hi 0)
  sign := Fin.snoc V.sign (U.sign 0)
  abs_sign := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using U.abs_sign 0
    | cast i => simpa only [Fin.snoc_castSucc] using V.abs_sign i
  windows := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using U.windows 0
    | cast i => simpa only [Fin.snoc_castSucc] using V.windows i
  left := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using U.left 0
    | cast i => simpa only [Fin.snoc_castSucc] using V.left i
  right := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using U.right 0
    | cast i => simpa only [Fin.snoc_castSucc] using V.right i
  slope := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using U.slope 0
    | cast i => simpa only [Fin.snoc_castSucc] using V.slope i
  separated := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt hij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hs i
      | cast j =>
        simpa only [Fin.snoc_castSucc] using V.separated (show i < j from hij)

end
end DeepChord

