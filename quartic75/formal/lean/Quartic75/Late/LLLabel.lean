import Quartic75.Late.LLIntegral
import Quartic75.Late.LLWall
import Quartic75.Late.LLReduction
import Quartic75.Late.LLSecant
import Quartic75.Center.WCRelabel

/-! # Transport from logarithmic turn coordinates to the deficit

The exponential weight contributes N to the logarithmic derivative.
The order of the endpoints and the sign of the bracket both reverse.
-/

namespace LateChord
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

theorem Good.deriv_eq (hl : Good l) : deriv N l = deriv wall l + deriv arc l := by
  have he : N =ᶠ[𝓝 l] (fun t => wall t + arc t) :=
    hl.eventually.mono (fun _ ht => N_eq ht)
  exact ((hl.wall_der.hasDerivAt.add hl.arc_der.hasDerivAt).congr_of_eventuallyEq he).deriv

theorem Good.n_der2 (hl : Good l) :
    HasDerivAt (deriv N) (deriv (deriv wall) l + deriv (deriv arc) l) l := by
  have he : deriv N =ᶠ[𝓝 l] (fun t => deriv wall t + deriv arc t) :=
    hl.eventually.mono (fun _ ht => ht.deriv_eq)
  exact (hl.wall_der2.hasDerivAt.add hl.arc_der2.hasDerivAt).congr_of_eventuallyEq he

theorem Good.n_bound (hl : Good l) : |deriv (deriv N) l| ≤ 2*10^19 := by
  rw [hl.n_der2.deriv,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hl.wall_bound hl.arc_bound)

private theorem bound (n : ℕ) (hn : n ≤ 20000) : 1/Center75.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Center75.G_ge n hn)

namespace Bracket
variable (B : Bracket)

private theorem unweight {s : ℝ} (hl : Good l) (hs : margin B.tier < s*N l) :
    1/Center75.G < s*test (h l) := by
  have hr : tau l ≤ 1 := by linarith only [hl.scale]
  rw [N,mul_left_comm] at hs
  have he : 0 < tau l*(s*test (h l)) :=
    (lt_of_lt_of_le (by positivity) B.margin_min).trans hs
  have hp : 0 ≤ s*test (h l) := (pos_of_mul_pos_right he (tau_pos l).le).le
  exact ((bound 106 (by decide)).trans B.margin_min).trans_lt
    (hs.trans_le (mul_le_of_le_one_left hp hr))

theorem left : (-B.sign)*test (h B.hi) < -(1/Center75.G) := by
  rw [neg_mul]
  exact neg_lt_neg (B.unweight B.good_hi B.pos)

theorem right : 1/Center75.G < (-B.sign)*test (h B.lo) := by
  apply B.unweight B.good_lo
  rw [neg_mul]
  linarith only [B.neg]

theorem slope_h {t : ℝ} (ht : t ∈ Icc (h B.hi) (h B.lo)) :
    1/Center75.G < |deriv test t| := by
  have hc : ContinuousOn h (Icc B.lo B.hi) :=
    fun s _ => (h_der s).continuousAt.continuousWithinAt
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc' B.ordered.le hc ht
  have hN := B.net_slope (fun l hl => (B.good _ hl).n_der.differentiableAt)
    (fun l hl => (B.good l hl).n_der2.differentiableAt) (fun l hl => (B.good l hl).n_bound) hs
  exact (bound 43 (by decide)).trans_lt (hN.trans_le (B.good _ hs).net_le)

end Bracket

variable {n : ℕ}

def lateWindows (b : Fin n → Bracket)
    (hs : ∀ {i j}, i < j → (b j).hi < (b i).lo) : Center75.WindowData n where
  lo i := h (b i).hi
  hi i := h (b i).lo
  sign i := -(b i).sign
  abs_sign i := by rw [abs_neg,(b i).abs_sign]
  windows i := ⟨(b i).good_hi.h_bounds.1,h_anti (b i).ordered,(b i).good_lo.h_bounds.2⟩
  separated := fun hij => h_anti (hs hij)
  left i := (b i).left
  right i := (b i).right
  slope i _ hi := (b i).slope_h hi

private def prepend (U : Center75.WindowData 1) (V : Center75.WindowData n)
    (hs : ∀ i, U.hi 0 < V.lo i) : Center75.WindowData (n+1) where
  lo := Fin.cons (U.lo 0) V.lo
  hi := Fin.cons (U.hi 0) V.hi
  sign := Fin.cons (U.sign 0) V.sign
  abs_sign := Fin.cases (U.abs_sign 0) V.abs_sign
  windows := Fin.cases (U.windows 0) V.windows
  separated := by
    intro i j hij
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      induction i using Fin.cases with
      | zero => exact hs j
      | succ i => exact V.separated (Fin.succ_lt_succ_iff.mp hij)
  left := Fin.cases (U.left 0) V.left
  right := Fin.cases (U.right 0) V.right
  slope := Fin.cases (U.slope 0) V.slope

def windows (wide : WideChord.Bracket) (b : Fin n → Bracket)
    (hs : ∀ {i j}, i < j → (b j).hi < (b i).lo) : Center75.WindowData (n+1) :=
  prepend wide.toWindows (lateWindows b hs) (fun i => (b i).good_hi.wide_below wide.mem_hi)

theorem count_of_brackets (wide : WideChord.Bracket) (b : Fin n → Bracket)
    (hs : ∀ {i j}, i < j → (b j).hi < (b i).lo) :
    (↑(24+2*n) : ℕ∞) ≤ (Dynamics.hyperbolicCycles field).encard := by
  rw [show 24+2*n = 22+2*(n+1) by omega]
  exact Center75.count_of_windows (windows wide b hs)

#print axioms count_of_brackets
end
end LateChord

